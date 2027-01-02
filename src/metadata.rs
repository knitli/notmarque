use crate::{EventRef, History, HistoryError, Summary, history::Shared};
use alloc::collections::{BTreeMap, btree_map::Entry};
use core::{fmt, ops::Range};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MetadataError {
    Unknown(EventRef),
    Duplicate(EventRef),
    Conflict(EventRef),
    History(HistoryError),
}

impl fmt::Display for MetadataError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unknown(k) => write!(f, "unknown event {k:?}"),
            Self::Duplicate(k) => write!(f, "duplicate metadata for {k:?}"),
            Self::Conflict(k) => write!(f, "conflicting metadata for {k:?}"),
            Self::History(e) => e.fmt(f),
        }
    }
}

impl core::error::Error for MetadataError {}

/// A history and a sparse table of typed payloads. All occurrences of the same
/// producer key share one entry. Diagnostics never include payload values.
pub struct Annotated<U, M> {
    history: History<U>,
    table: BTreeMap<EventRef, Shared<M>>,
}

impl<U, M> fmt::Debug for Annotated<U, M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Annotated")
            .field("history", &self.history)
            .field("entries", &self.table.len())
            .finish()
    }
}

impl<U, M> Clone for Annotated<U, M> {
    fn clone(&self) -> Self {
        Self {
            history: self.history.clone(),
            table: self.table.clone(),
        }
    }
}

impl<U> History<U> {
    /// Attach at most one payload per existing event key. Omitted keys remain unannotated.
    ///
    /// ```
    /// use marque::{Builder, History, Run, Space};
    /// let mut b: Builder = Builder::new(1, Space::new(0, 2), Space::new(1, 1));
    /// b.push(7, Run::replace(2, 1).unwrap()).unwrap();
    /// let step = b.finish().unwrap();
    /// let key = step.events()[0].reference;
    /// let tagged = History::from(step).annotate([(key, "glyph 27")]).unwrap();
    /// assert_eq!(tagged.get(key), Some(&"glyph 27"));
    /// assert_eq!(tagged.erase().len(), 1);
    /// ```
    pub fn annotate<M>(
        &self,
        entries: impl IntoIterator<Item = (EventRef, M)>,
    ) -> Result<Annotated<U, M>, MetadataError> {
        let mut table = BTreeMap::new();
        for (key, value) in entries {
            let Entry::Vacant(slot) = table.entry(key) else {
                return Err(MetadataError::Duplicate(key));
            };
            slot.insert(Shared::new(value));
        }
        let selected = Annotated::select(self.clone(), &table);
        if selected.table.len() != table.len()
            && let Some(key) = table.keys().find(|key| !selected.table.contains_key(key))
        {
            return Err(MetadataError::Unknown(*key));
        }
        Ok(selected)
    }
}

impl<U, M> Annotated<U, M> {
    fn select(history: History<U>, entries: &BTreeMap<EventRef, Shared<M>>) -> Self {
        let mut table = BTreeMap::new();
        if !entries.is_empty() {
            history.visit_keys(&mut |key| {
                if let Some(value) = entries.get(&key) {
                    table.entry(key).or_insert_with(|| value.clone());
                }
            });
        }
        Self { history, table }
    }

    pub fn history(&self) -> &History<U> {
        &self.history
    }

    pub fn get(&self, key: EventRef) -> Option<&M> {
        self.table.get(&key).map(AsRef::as_ref)
    }

    /// Present entries in producer key order.
    pub fn entries(&self) -> impl ExactSizeIterator<Item = (EventRef, &M)> {
        self.table.iter().map(|(&k, v)| (k, v.as_ref()))
    }

    /// Transform each present entry once. The result may borrow the original payloads.
    pub fn map<'a, N>(&'a self, mut f: impl FnMut(EventRef, &'a M) -> N) -> Annotated<U, N> {
        Annotated {
            history: self.history.clone(),
            table: self
                .entries()
                .map(|(k, v)| (k, Shared::new(f(k, v))))
                .collect(),
        }
    }

    /// Release this table's handles while preserving every step and event.
    pub fn erase(self) -> History<U> {
        self.history
    }

    /// Materialize structural endpoints only. The caller still owns this table.
    pub fn compact(&self) -> Summary<U> {
        self.history.compact()
    }

    /// Retain only entries referenced by the selected stage occurrences.
    pub fn between(&self, range: Range<usize>) -> Result<Self, HistoryError> {
        Ok(Self::select(self.history.between(range)?, &self.table))
    }

    /// Compose if shared keys agree. Copies table handles without cloning payloads.
    pub fn then(&self, next: &Self) -> Result<Self, MetadataError>
    where
        M: Eq,
    {
        self.then_by(next, |_, a, b| a == b)
    }

    /// Check agreement on every shared key. Use a consistent equivalence
    /// relation across joins. Equal entries retain the left handle.
    pub fn then_by(
        &self,
        next: &Self,
        agree: impl Fn(EventRef, &M, &M) -> bool,
    ) -> Result<Self, MetadataError> {
        let history = self
            .history
            .then(&next.history)
            .map_err(MetadataError::History)?;
        let mut table = self.table.clone();
        for (&key, value) in &next.table {
            match table.entry(key) {
                Entry::Vacant(slot) => {
                    slot.insert(value.clone());
                }
                Entry::Occupied(slot) if !agree(key, slot.get(), value) => {
                    return Err(MetadataError::Conflict(key));
                }
                _ => {}
            }
        }
        Ok(Self { history, table })
    }
}
