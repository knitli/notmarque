# marque · Composition and ambiguity

Design for [knitli/notmarque](https://github.com/knitli/notmarque) · 1 January 2027 · Decisions adopted · Lean 4 specification and proofs

**Contract.** Record immutable ordered transformations. Compose them in a persistent tree, preserving the ordered steps by default. A consumer can explicitly discard history in exchange for an exact endpoint summary. Positions, structural correspondence, derivation and operation history answer different questions.

**Acceptance criterion.** If a document goes through three transformations, a caller who caches the first two together must get the same answers as one who caches the last two together. This holds in both directions, including when text disappears, an intermediate version is empty, or several mappings remain plausible.

The [ICU 79.1 implementation](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/common/edits.cpp#L254-L400) makes an excellent reference for one stage. Its operation for producing a new, flat edit sequence fails that acceptance criterion. The ICU4C experiment tested 111,396,481 short three-stage histories. Grouping changed at least one forward or reverse position in 3,555,157 of them. One two-letter example is enough to see the problem.

[Decisions](#four-decisions) · [Counterexamples](#1-what-breaks-when-we-flatten) · [Semantics](#2-the-contract) · [Composition](#3-composition) · [Canonical right inverse](#a-canonical-right-inverse) · [PDF example](#4-a-pdf-ingestion-example) · [Rust design](#5-rust-design) · [Verification](#6-verification) · [ICU source review](#7-icu-source-review) · [Measurements](#8-experimental-record)

## Four decisions

| Decision | Contract |
|---|---|
| 1. Composition | A persistent, lazily composed tree retains the full sequence. A different grouping must agree on every specified observation. Discarding structural history requires an explicit operation. |
| 2. Insertion boundaries | A cursor can precede or follow each logical insertion. A producer may buffer one insertion in many chunks. Flushing a buffer creates no cursor placement. |
| 3. Replacements | Default to opaque alignment and unknown derivation. A producer may supply structured internal correspondence, independently of the logical event boundary. Preserve known derivation, known absence and unknown as distinct claims. |
| 4. Retention | Stable event keys connect structural history to an optional, separate, strongly typed metadata table. An entry can be an external reference. Retaining text is opt-in and host-controlled. |

**Proof status.** Lean proves associativity for the full endpoint summary and for the ordered history exposed by the tree. The executable finite reference model has the same endpoint answers as the history for every well-formed tree. Lean also proves [why one ordinary step is insufficient](#the-problem-survives-without-insertions-or-deletions) and [why endpoint answers cannot recover history](#history-and-equivalence). A [canonical right inverse](#a-canonical-right-inverse) now produces a minimum-cost synthetic explanation of every realizable endpoint table. See [what Lean checks](#what-lean-checks) for the exact scope.

The four decisions above leave room for detailed conventions. This specification makes two explicit choices for review. It keeps every distinct pair of evidence labels across competing routes (§3), and requires overlapping metadata entries to agree before merging tables (§5).

## 1. What breaks when we flatten

### A two-letter example

Take these four versions. Each ASCII letter occupies one unit. A **cut** is a boundary between units. Cut 0 precedes the first letter.

| Stage | Before | After | What the producer recorded |
|---|---|---|---|
| P | `ab` | `b` | Delete `a`, keep `b` |
| Q | `b` | `xb` | Insert `x`, keep `b` |
| R | `xb` | `Z` | Replace both letters together with `Z` |

Ask two questions. Where is the old cut between `a` and `b`? Where did the beginning of `Z` come from?

| ICU4C 79.1 operation | Final fine edits | Original cut 1 → final | Final cut 0 → original |
|---|---|---:|---:|
| Merge P and Q, then merge R | Replace 2 with 1 | 1 | 0 |
| Merge Q and R, then merge P | Delete 1, replace 1 with 1 | 0 | 1 |
| Look up each stage in sequence, reversing the order for reverse lookup | No merged record | 1 | 1 |

**Neither merged record reproduces both sequential answers.** The difference reaches a caller's index query. It goes beyond a disagreement over how many edits to display.

When P and Q merge first, the upstream deletion and downstream insertion meet at cut 0 of `b`. ICU emits the insertion first. Its flat sequence is now “insert, delete, keep.” The final replacement straddles the deletion and absorbs it. In the other grouping, merging Q and R first produces one replacement. P's deletion remains at the beginning.

ICU deliberately tests the insertion-first convention. Its API describes a two-input merge and makes no associativity promise. This is a reason to choose different semantics for the Rust library, independent of whether ICU should change.

**Answer under this contract.** The forward cut can land at 0 or 1. The reverse cut can land at 0 or 1. For the *content* of `Z`, the replacement consumed the original `b` and the newly inserted `x`. It could have used either or both. There is no path from the deleted `a` to `Z`. No unit of `Z` is certified as an unchanged copy. These answers coexist.

### The problem survives without insertions or deletions

Consider `ab` → `aXY` → `ZY`. The first step changes `b` into `XY`, and the next changes `aX` into `Z`. Each replacement is indivisible in the producer's record.

| Final unit | Possible original units | Reason |
|---|---|---|
| `Z` | `a`, `b` | Its input was `aX`. The `X` was part of the replacement of `b`. |
| `Y` | `b` | The second step copied `Y` unchanged. |

A single replacement of two units with two would falsely include `a` among the possible sources of `Y`. Splitting that replacement into two one-to-one changes would falsely exclude `b` from the sources of `Z`.

This is a **limit of the representation**. In a flat stream, each replacement pairs one disjoint input block with one disjoint output block. Two output units in the same block have identical candidate input sets. Units in different blocks have disjoint sets. Here the two sets overlap without being equal. No choice of tie-break or improved flat merge algorithm can encode that answer using only those operations.

Lean proves this for the full step vocabulary, including structured groups and aligned edits. Every single step has a rectangle property. If it connects `a` to `Z`, `b` to `Z` and `b` to `Y`, it must also connect `a` to `Y`. The two-step example has the first three links and lacks the fourth. This argument concerns plain structural links, before a caller even asks for their labels. See `Step.rectangular` and `Cases.no_single_step`.

ICU actually produces a single 2-to-2 change. Sequential forward lookup of original cut 1 yields 1, and lookup in the merged record yields 2.

### A single interval can invent positions

An opaque replacement contracts two units to one. Another expands that unit to three. Where can the original interior cut land?

1. The first stage has no internal alignment information. The permitted cuts are 0 and 1.
2. Both are endpoints. They map to 0 and 3 in the next stage.
3. The result is **{0, 3}**. Its bounding interval includes 1 and 2. Neither is reachable.

This is why a result of the form “exact, somewhere in this range, or deleted” is insufficient. There may be holes. And deleting content can leave a perfectly well-defined position.

## 2. The contract

### Coordinates and records

A **space** identifies one immutable version of a sequence. It carries a caller-supplied version key, a unit, and a length. Two different pages with the same byte length are different spaces. Each space of length *n* has *n* units and *n + 1* cuts. Units and spans use half-open intervals. Sets of cuts use discrete, inclusive endpoints.

One **step** covers the entire source and destination in order. A step contains logical events. Each event has a stable identity and a nonempty ordered list of primitive records. A structured replacement groups its records under one event. The records determine geometry. The event supplies identity and scope. A flush writes bytes to storage without ending a logical record. The producer supplies the records as it transforms the input. The library can work with lengths, structural evidence and event keys alone.

| Record | Consumes | Produces | Evidence |
|---|---:|---:|---|
| Keep(k) | k | k | The producer asserts unchanged, unit-for-unit correspondence with known derivation. |
| Aligned(k) | k | k | The producer explicitly pairs corresponding units while reporting a change. Derivation is an independent field. |
| Replace(m, n) | m | n | Opaque block correspondence. Internal alignment is unspecified. Default derivation is unknown. |
| Insert(n) | 0 | n | This output was introduced here. |
| Delete(m) | m | 0 | This input was removed here. |

All displayed parameters are positive. A builder accepting length pairs classifies one zero as an insertion or deletion and ignores zero-to-zero and zero-length keeps. Reject an attempt to attach an edit event to a no-op. A storage layer may pack adjacent keeps together if it can reproduce the recorded boundaries. Adjacent primitive changes retain separate positions in the fine stream, including repeated insertions at one cut. Several primitives may share one logical event key. Physical compression must preserve every observable fine boundary and group.

Equal lengths do not imply a keep. Even changing a word and restoring it leaves two recorded changes. A producer that knows a prefix survived should emit that keep explicitly. Wrapping the whole paragraph in a replacement forfeits that precision.

An atomic insertion has one sealed length, the sum of its chunks. The builder emits one Insert at seal time. Zero-length chunks are inert. Two distinct sealed insertions retain their intervening cut, even under one higher-level user action. Surrounding an operation with a group never adds synthetic cut boundaries. Structured replacements must cover both declared lengths exactly. The containing event may carry a separate whole-operation derivation claim. Do not propagate it as a claim about each child pair.

### Four queries

| Query | Typical caller | Result |
|---|---|---|
| Place a cut | Cursor, bookmark, insertion point | All permitted positions in the other version, with optional earlier/later selection |
| Trace a span | Diagnostic, highlight, source lookup | A correspondence between fragments, with copy evidence, opaque changes, and insertions or deletions |
| Inspect events | Review, debugging, change auditing | The original ordered edits, including those with no surviving endpoint, when history is retained |
| Inspect derivation | Provenance review | Scoped path evidence for each associated pair, plus original producer claims where history is available |

A point query cannot tell a consumer whether a character survived. A span query cannot reconstruct changes that left no surviving material. The event log describes operations the producer actually reported. If the producer supplied only two snapshots, the library cannot recover an authoritative history.

### Cut placement

These are **directional placement rules**. Read each record relative to its own source and destination starts. Add the destination start to every local result.

| Record | Source cut | Allowed destination cuts |
|---|---|---|
| Keep(k) or Aligned(k) | i from 0 through k | {i} |
| Replace(m, n) | 0 or m | {0} or {n}, respectively |
| Replace(m, n) | Strictly between 0 and m | Every integer from 0 through n |
| Delete(m) | Any cut from 0 through m | {0} |
| Insert(n) | The one source cut | {0, n} |

Take the union from **all** records touching a cut. The empty identity has cut 0 → {0}. For reverse placement, swap the axes of each record, exchange insert and delete, and apply the same rules in the original text order. Traverse the stages in reverse.

Each logical insertion has two exterior placements. An old cursor can stay before it or follow it. One insertion of two units gives {0, 2}. Two successive insertions of one unit at the same source cut give {0, 1, 2}. The distinction depends on the producer's choice of granularity. Storage chunks must never create new events. For an opaque replacement, the cursor was *inside material that changed*, so there is no reason to rule out interior destinations.

**What a singleton means.** A set with one member means there is one permitted destination. It says nothing about whether the journey was exact. If a replacement creates several choices and a later deletion collapses them all to cut 0, return {0}. An explanation can still show the earlier ambiguity. Derive that explanation from the steps.

**What reverse means.** Reverse placement answers where a cursor attached to the other version would go. It uses a separate relation from the mathematical inverse of forward placement. For a 2-to-1 replacement, forward cut 1 can land on 0. Reverse cut 0 is anchored at 0. Consumers asking which source units could have contributed should use the span query.

**What an empty range means.** A span with equal endpoints contains no material. Its content trace is empty. A caller who wants a caret uses the cut operation. Neither operation silently grows the range to include an insertion.

### Content correspondence

Assign each unit its own conceptual position for the specification. An implementation can work with runs.

- A keep connects each input unit to exactly its output counterpart. Mark the edge as copied.
- An aligned change connects corresponding offsets. This certifies alignment. Derivation can be known, absent or unknown.
- An opaque replacement connects every input unit in its block to every output unit in its block. It records a structural association even when the producer explicitly denies derivation. A block-wide claim of known derivation alone cannot establish that any particular unit pair is causally connected.
- An insertion connects a distinct local origin for each new unit to its output. A deletion connects each consumed unit to a local endpoint where its path stops. Identify these by step occurrence, event, primitive index and local offset while the history is available. **Never connect a deletion to an insertion just because their cuts coincide.**

In particular, an opaque edit can hide added or removed material. Only explicit insertions and deletions warrant those specific claims. A producer can report a change reason, but the library cannot discover unreported operations.

For a destination span, follow its units back to original units or insertion events. For a source span, follow its units forward to destination units or deletion events. Include both outcomes when a replacement expands an input and only part of the output survives. An uninterrupted path of keeps between original and final units certifies a copy. Any path containing an opaque edge carries only block-level alignment evidence.

Return the correspondence **per fragment**. Keep the queried subrange, the counterpart range or event, and the joint alignment and derivation evidence. A copied or aligned fragment is an offset-preserving diagonal. An opaque fragment pairs whole ranges. Do not merge adjacent fragments whose evidence or links differ. A convenience operation may union all matching regions for display. Keep the richer answer accessible.

A span can cross a deleted region without any surviving unit tracing back to it. To explain the gap, expose the step's actual edits between the surviving fragments separately. A removed separator is useful context without being a source of the surviving letters.

## 3. Composition

### The tree denotes an ordered sequence

A step from A to B can be followed by one from B to C only if the intermediate **version, unit and length all agree**. Validate before returning a composed value. Placing two independent blocks side by side instead requires adding their lengths and shifting offsets. That operation is distinct from following one transformation with another. The caller is responsible for binding its version keys to actual immutable data. Length agreement alone cannot establish that the same data reached both stages.

Let P then Q mean perform P first. A composition node stores the operands. Its ordered leaves are the concatenation of their ordered leaves. A zero-step chain at a named space is the identity. A real transformation consisting entirely of keeps can cross a version boundary and remain visible in history. Rebalancing must preserve both this sequence and its endpoint meaning. Lazy caches are optional. A subtree used twice has two occurrences even when it shares storage.

The following laws specify observable behavior, independent of the storage layout.

### Positions compose by set image

For an input cut x, let P(x) be its set of destination cuts. Then

**(P then Q)(x) = ⋃ { Q(y) for y in P(x) }.**

The set after three stages consists of every z reachable along a path through the two intermediate versions. Both ways of grouping the steps allow exactly the same intermediate paths. This gives associativity, including for disjoint sets and collapsed choices. The identity sends each cut to itself.

There is a cheap way to answer two common queries. For these rules, both the least and greatest permitted cut are nondecreasing functions of the source cut. Inside each record this follows directly from the table. At a seam the previous record ends and the next starts at the same destination cut, with any insertions advancing only forward. Thus

- Earliest through P then Q equals earliest through Q applied to earliest through P.
- Latest through P then Q equals latest through Q applied to latest through P.

This proves that callers who need only extremes can skip enumerating other choices. Equality of the extremes also decides uniqueness. An interval between them is a bound. Return it under a distinct name. Preserving only bounds loses membership and explanations.

The choices describe one cut at a time. They make no joint claim about two cursor positions. Two independently selected answers could cross inside a replacement. Do not map a span by resolving two cut queries, and do not offer arbitrary per-stage tie-breaking as an associative operation.

### Content composes by reachability

For ordinary units, C is copied alignment, K is known unit alignment (including copies), and S is every structural association. Thus C ⊆ K ⊆ S. For P then Q, join paths on the **same intermediate unit**. Membership in K asserts a correspondence, independently of whether any content derived from its counterpart.

| Question | Rule for P then Q |
|---|---|
| Can unit a be associated with c? | Some b connects a to b in S(P) and b to c in S(Q). |
| Is there an unchanged or precisely aligned path? | Join C with C for copies and K with K for known alignment. |
| Was some input removed? | Keep P's deletion endpoints. Also follow P's associations to Q's deletion endpoints. |
| Was some output introduced? | Keep Q's insertion origins. Also follow P's insertion origins through Q. |

For reverse content queries, follow the same edges backwards. Unlike cut placement, ordinary source-to-target content reachability and target-to-source reachability **are** transposes. If an original unit reaches a final unit, the reverse query must include it, with the same evidence.

Relational composition is associative because the choice of grouping never changes the intermediate witnesses. The full record is the ordered graph of steps, including internal paths that start at an insertion and end at a deletion. Joining its layers in either order yields the same graph. A trace can show the edits on a path without materializing all possible paths. Never use the union of all touched source and destination ranges to infer new pairings.

### Evidence across a path

Record one **pair** of labels per path. Its first component is copied, aligned or opaque. The second is the derivation status along the reported path. A keep carries copied and known. For two successive links, take the less precise alignment. Combine derivation as follows.

| First link, then second | Known | Unknown | Absent |
|---|---|---|---|
| Known | Known | Unknown | Absent |
| Unknown | Unknown | Unknown | Absent |
| Absent | Absent | Absent | Absent |

“Absent” means the producer asserts independence through this link. It breaks that derivation route. “Unknown” leaves the route unresolved. These rules describe what the reported links support. They make no claim about unrecorded sources.

**Scope matters.** For a path through two opaque blocks, “known” means that the constituent operations each report derivation at their own scopes. The intermediate material relevant to one operation could be unrelated to the part used by the next. A query about a particular unit pair therefore weakens opaque plus known to unknown. Explicit absence still blocks that path. A user with full history can retrieve the original scoped assertions. A replacement group has its own claim in history. Endpoint semantics use only leaf claims.

**Alternative routes.** Keep the set of distinct label pairs for each ordered pair of units. Union removes duplicate evidence, preserving all different answers. Never combine the best alignment on one path with the strongest derivation on another. The ordered primitives give a stronger guarantee. Lean proves that a copied or aligned route excludes any competing endpoint or label at either end. It also excludes a loss at its input and a fresh origin at its output. Multiple distinct labels between the same units can arise only through opaque routes.

For example, replace one unit with three under a known whole-block claim. Align the three separately with claims of known, unknown and absent. Replace the three with one under another known block claim. The original and final units now have three distinct labels, all opaque. The library preserves all three. The unit-level answer is unknown because the only route carrying known derivation has opaque alignment. See `Marque.Cases.mixed`.

For a consumer asking whether *any* recorded route certifies unit derivation, a known unit witness suffices. With no known witness and at least one unresolved path, the answer stays unknown. A nonempty set of exclusively absent paths establishes absence among recorded routes. A pair with no structural path has no report at all. That state conveys no assertion of independence. The full evidence set remains available even when the consumer requests a simpler display.

| Evidence for the queried unit pair | Result of `report` |
|---|---|
| No structural path | No report |
| A copied or aligned route with known derivation throughout | Known |
| No such route, and at least one unknown unit claim, including known derivation at opaque scope | Unknown |
| At least one route, all with explicit absence somewhere along the route | Absent |

This rule for composing routes is a design choice. A consumer needing a guarantee about *every* source or a complete causal account must inspect the evidence and source coverage separately.

### History and equivalence

The strongest equality for this design compares stages and their fine edit records, including event identities. Two chains can agree on endpoint queries and still have different histories. For example, insert one unit into an empty sequence and delete it in the next step. The final content trace is empty. The only cut lands on 0. History contains two edits. An empty step between the same two empty versions produces the identical table with no edits. Lean proves that no function of the table can recover the event keys in order for every history.

The following optimizations have different contracts.

| Representation | Safe use | Information lost |
|---|---|---|
| Persistent tree with original steps | Full structural history and endpoint queries | None of the structural records |
| Explicit endpoint summary | Both cut directions, all labelled unit links and surviving introduction or loss evidence | Intermediate versions, identities, path multiplicities, group claims and internal events |
| Cache of least and greatest cut functions | Bounds, uniqueness, earliest and latest | Holes, reasons, content |
| Coarse groups of adjacent changes | Display and change counts at the chosen granularity | Internal anchors and edit distinctions |
| ICU-style flattened edit stream | Explicit interoperability or a rough summary | Potentially positions, associations and history |

**Explicit compaction.** Materialize the endpoint observations of a subtree. Retain the two directional cut relations, the set of joint labels for each input/output pair, and the labels reaching a deletion or leaving an insertion. For the latter two, keep an anonymous terminal or origin, with a neutral label at the event itself. This label describes the empty stretch to the event. It never certifies a copied unit across the event. Subsequent composition must give identical endpoint answers even when only one child was compacted. Return a distinct type without a history query. Report history as unavailable to any adapter that expects it. An unavailable log cannot be interpreted as an empty log.

Content release, metadata erasure and structural compaction are independent choices. An exact endpoint summary can be *larger* than its input tree. “Compact” permits discarding history and carries no size guarantee. A summary of outer bounds alone does not meet this contract.

If an ICU-style merge is added later, expose it as an explicitly lossy export, document its fold order and return a separate result type. It must never substitute for a chain in a cache or become the default meaning of composition.

### A canonical right inverse

An endpoint table can answer a useful reconstruction question. **What is the smallest synthetic history that would give exactly these answers?** This is useful for explaining a complicated correspondence, minimizing test cases, and comparing two implementations that produce different event logs.

Write *P* for materialization. A table *t* is **realizable** when some well-typed tree *h* satisfies *P(h) = t*. The functions `project` and `canonical` restrict the codomain of *P* to precisely those tables and supply a section *S*. Lean proves

$$
P(S(t)) = t
$$

for every realizable *t*, on every pair of endpoint versions. Equality here includes order and multiplicity in all five stored lists. Both cut directions, every paired path label, and the anonymous introduction and loss labels agree exactly. The earlier impossibility theorem about recovering the original history still holds. In general, *S(P(h))* can differ from *h*.

**Choosing a representative.** We need a convention because different explanations can have equal endpoint evidence. For this specification, minimize

$$
W(h) = s + r + \sum_{i=1}^{s-1}|V_i|
$$

where a history of *s* stages and *r* primitive records passes through the internal versions $V_1$ through $V_{s-1}$. The sum is zero for a history with fewer than two stages. A zero-stage identity costs zero and requires identical endpoint versions. A silent stage between two differently named empty versions costs one. Event IDs, group boundaries, payloads and balancing nodes carry no weight. The width term favors explanations with short intermediate versions. A different unit of measurement can change the preferred explanation. This objective is a design convention, independent of the four adopted decisions.

At a fixed cost, take the first match in a specified order. Try a single stage first. For a longer history, enumerate the first stage's record count, the next version's length, that stage's script, and the remaining history in order. Within a script, try keeps, aligned changes, opaque replacements, deletions and insertions in that order. Widths increase within a kind. Try claims in the order unknown, known, absent. This makes a reproducible choice among ties. Several histories can minimize the same cost.

**Why the search terminates.** For any budget, the number of stages, the number of records and all internal lengths are bounded. With fixed neighboring lengths, each primitive width has finitely many possible values. Use a standard tree shape, give each primitive its own synthetic event, remove optional group claims and assign deterministic fresh internal version keys. Lean proves that every original tree has a representative in this enumeration at its own cost. This includes histories that reuse a version key or an event. Arbitrarily large host identifiers do not enlarge the search.

The algorithm tries increasing costs starting at zero. The existence proof for a realizable input is erased at runtime. The search sees the table alone. Lean proves that the chosen history has minimum cost among **all** histories producing that table, including histories outside the enumerated naming and grouping conventions. It also proves that no earlier candidate at that cost matched.

**What the examples show.** These results come from running the Lean reference implementation. All rows reproduce the complete table.

| Input | Original cost | Minimum | Selected explanation |
|---|---:|---:|---|
| Insert then delete, with distinct empty endpoint versions | 5 | 1 | A single silent stage with no events |
| Delete then insert at the same cut | 4 | 4 | Separate loss and introduction across an empty intermediate version |
| Contract two units to one, then expand to three | 5 | 5 | Two stages retain the hole in the cut set {0, 3} |
| `ab` → `aXY` → `ZY` | 9 | 9 | Two stages retain the three possible unit links |
| `ab` → `b` → `xb` → `Z` | 11 | 11 | Three stages retain ambiguity and the loss of `a` |
| PDF ligature and line break in §4 | 16 | 5 | One stage with Keep(2), Replace(3, 2, known), Delete(2), Keep(2) |
| Three competing routes in §3 | 14 | 14 | The first minimum uses a keep where the producer reported an aligned change with known derivation |

The last row is an important limit on interpretation. Opaque operations before and after the middle stage hide the distinction between a keep and that particular aligned edit. Two equally cheap histories disagree about what happened. The three endpoint labels survive, and the unit-level report remains unknown. Synthetic references belong to the explanation alone. They cannot safely identify original metadata or support a claim about the historical operation. Keep the real history wherever that difference matters.

**Composition after reconstruction.** Let *N(h) = S(P(h))* be normalization. Lean proves that two normalized trees are literally equal exactly when their endpoint semantics agree. Normalization is idempotent. When combining two representatives, concatenate them and normalize again. The resulting operation is associative as equality of the returned trees. For canonical operands the empty identity is neutral.

There is also a general limit. In this model an edit can return to a previously named version. Insert a unit into an empty version, then delete it and return to that version. The joined table is the identity. If representatives preserved ordinary concatenation, the identity's stage count would have to equal twice itself, hence zero. The insert and delete must each have a positive stage count because the endpoint versions differ. Their sum cannot be zero. Lean therefore rules out **any** global section with additive stage counts, even before requiring equality of event sequences. This proof uses the ability to revisit a version.

**External inputs.** There are three entry points.

| Input | Operation | Scope of the answer |
|---|---|---|
| Table known to be realizable | `canonical` | Total on its declared domain and exact on all five lists |
| Raw table and a finite budget | `through t n` | A hit gives the same canonical answer at every sufficient budget. A miss rules out all witnesses of cost at most *n*. |
| Unordered or duplicated rows with a realizable meaning | `byMeaning`, or `through t.repack n` with a budget | Reproduce all decoded relations in standard order, dropping duplicate rows |

Repacking cannot make an impossible relation realizable. The bounded operation gives no general decision procedure for unrealizable inputs. Each bucket can be large even when the endpoint lengths are tiny. Use this exhaustive algorithm for small cases and as a reference for testing faster methods. The default composition operation continues to preserve the producer's history.

## 4. A PDF ingestion example

A page extractor has already established reading order. The first line ends in a ligature and a hyphen. The second contains the remainder of the word. Use UTF-8 bytes. In the table, `\n` denotes one line feed.

| Version | Text | Length | How it was produced |
|---|---|---:|---|
| A | `ofﬁ-\nce` | 9 | Extracted text with U+FB01 |
| B | `offi-\nce` | 8 | NFKC normalization |
| C | `office` | 6 | Remove the line-wrap hyphen and line feed |

ICU4C 79.1 actually reported **Keep(2), Replace(3, 2), Keep(4)** for A → B. The next step is a deliberate example of a host decision, **Keep(4), Delete(2), Keep(2)**. Normalization alone cannot decide whether the hyphen belongs in the word.

Trace the final `ice`, bytes [3, 6), back to A.

| Final bytes | Extracted bytes | Evidence | Highlight |
|---|---|---|---|
| [3, 4) · `i` | [2, 5) · `ﬁ` | Opaque normalization | Whole ligature |
| [4, 6) · `ce` | [7, 9) · `ce` | Unchanged copy | Only those two letters |

The highlight consists of **two fragments**. The removed [5, 7) is the gap. A single covering range would highlight the hyphen and newline. Translating the two endpoints with ICU's fine iterator on the merged stream gives [5, 9), which misses the ligature and includes the gap.

One more query illustrates the distinction. At the cut before `c` in C, reverse placement gives cuts {5, 7} in A under the atomic deletion rule. The content of the `c` itself traces unambiguously to [7, 8).

### Boundary with the extractor

The extractor should retain a separate table connecting ranges of A to page, object, glyph cluster and geometry, at whatever precision it actually has. A synthetic line break may lack a glyph. A ligature may have only one box. OCR may know only the box for an entire word. Keep each limitation visible. An exact byte mapping cannot improve the precision of the original geometry.

Column reordering, repeated content, and assembly from multiple source documents belong in that table or a future general relation. A linear edit step cannot express an arbitrary permutation as keeps. Starting the chain **after** reading order is established lets a parser stay entirely in C coordinates while the host can still highlight A.

A diagnostic can highlight all candidate fragments with a precision indicator. An automated correction needs a stricter test. Require every queried unit to have a copied path to a single contiguous source interval, in order and without gaps. For the example, `ce` passes that textual test and `ice` fails. The host still decides whether the source format can safely be modified and whether its version is current.

### Granular change detection

Give the consumer two views. A reviewer can list all changes with their stage and two local ranges, plus a reason when the host supplies one. A consumer reusing a previous result can ask whether the underlying units still have uninterrupted copy paths. A paragraph can change offsets without changing its content. A later restoration can produce the same bytes without restoring those paths.

Copy evidence alone does not establish that a parser result is reusable. Inserting a letter immediately before a copied word can change the token. The host owns its context requirements and can query the boundary events or re-evaluate the enclosing region. When only before-and-after snapshots exist, any inferred alignment needs its own evidence label. Repeated text can admit several plausible alignments.

## 5. Rust design

The names below describe a proposed interface. No Rust implementation or published API is implied.

| Concept | Responsibility |
|---|---|
| `Space<U>` | Caller-defined immutable version key, length and unit marker U. A position or span refers to one space. |
| `Builder<U>` | Accept ordered records. Check cumulative lengths. Finish against the declared endpoints. |
| `Step<U>` | Immutable fine record stream with iteration, cut placement, span tracing and event lookup. |
| `History<U, M = ()>` | Ordered persistent tree plus optional metadata. `then` composes compatible histories. `between` selects a subchain by stage boundary. |
| `Summary<U>` | Structural endpoint queries after explicit compaction. Closed under further composition. |
| `CutSet<U>` | Sorted disjoint inclusive ranges of permitted integers. Expose membership, uniqueness, extremes and iteration over ranges. |
| `Trace<U>` | Query-specific fragment links and event references. Allow a consumer to request the union of regions or inspect the path. |
| `EventRef` | Stable producer step key and logical event key, independent of node addresses or storage offsets. |

Use a marker type for the coordinate unit and a runtime key for the version. This catches byte versus UTF-16 mistakes without requiring a fresh Rust type for every keystroke. A chain records step occurrences in sequence. If a producer legitimately reuses the same step, identify the occurrence in the chain separately from the producer's event reference. Grouping must never renumber the flattened sequence of occurrences.

**Metadata and text.** Keep the structural tree independent of M. Store one optional entry per logical event in a separate table. M can be a typed external ID, a borrowed value or an owned application record. A consumer can map payloads to a common type or compose structural projections without allocating a common payload. The metadata table must never decide correspondence or derivation. Missing metadata leaves structural evidence intact. The host owns key uniqueness, reference lifetimes and access policies. Avoid mandatory cloning or serialization of payloads for structural queries.

A lookup table is a partial function from stable event keys to values. To combine two tables, require agreement on every key present in both. Missing entries contribute nothing. The host can reconcile conflicting entries before composition. There is no silent overwrite. For three tables a merge can succeed in either grouping exactly when all three pairs agree on shared keys. Lean proves this law without requiring decidable equality on M. The host still needs a practical way to establish agreement, such as a shared immutable store or a common reference type.

The core retains neither original nor replacement bytes by default. Undo, verbatim review and replay require explicit content retention or version access. Removing a payload reference does not guarantee erasure of other copies. Keep retained source text out of diagnostics unless a caller deliberately supplies it.

**Unit policy.** One unit type throughout a chain. Use byte positions by default for Rust strings. A raw byte cut can be inside a UTF-8 scalar. The numeric layer must never use such a position to slice a string. A text adapter checks both boundaries against the actual version, reports invalid positions, and may offer a separately named outward expansion for display. The same issue arises for UTF-16 surrogate pairs and grapheme clusters. Do not silently round or treat byte counts as character counts.

**Errors.** Reject mismatched versions, units or lengths, reversed and out-of-domain queries, arithmetic overflow, and incomplete coverage. Check both running totals before committing each record. A rejected record leaves the builder as it was. Finishing an invalid builder or composing incompatible steps returns no partial result. Out-of-range input is distinct from valid input with no surviving content. Keep a one-past-the-end cut valid, including in an empty version.

**Storage.** Start with ordinary contiguous records carrying cumulative source and destination ends and the edit kind. Both totals are nondecreasing. A binary search finds the first possible hit, then a scan collects all incident records, including repeated ends for zero-width operations. Include zero-length sides at the beginning and end. Keep the fine stream authoritative and derive coarse views on demand. Compose by borrowing steps or sharing immutable storage. Provide a builder for long chains so repeated appends do not recopy every prefix. Keep leaves immutable. Internal nodes may cache independently verified summaries on demand. Tree height alone gives no guarantee of logarithmic queries. Validate any summary before treating it as equivalent to its subtree.

**Costs to target.** For a step with r records, use O(r) space, amortized constant-time append and O(log r + k) for a cut touching k records. Bounds-only lookups traverse the steps by tracking the two extreme positions. For a full set, sweep sorted input ranges through each step and union the emitted ranges. A billion-unit replacement is one block. Never allocate a billion entries to represent it. For content traces, keep a layered graph of intersecting fragments and event references. Emit detailed pairings on demand. The number of links can exceed the number of edits and enumerating all paths can be exponential.

**Scope.** Aim for safe Rust, `no_std` plus `alloc`, and zero required third-party dependencies in the core. ICU belongs in reference testing. A rope can supply edits later. A diff engine, PDF reader, policy engine, source text archive and undo system are independent consumers or producers. Shipping any of those is unnecessary for the first release.

### First release boundary

1. A finished single step with fine and coarse iteration, changes-only views, full source and destination ranges, and the offset in the concatenation of changed output. Make a separately named ICU fine-index policy available on a single step for callers that need its conventional answer.
2. Checked, history-preserving composition, explicit summary extraction, exact cut sets, forward and reverse fragment queries, three-state derivation and a separately typed metadata layer. Ship the PDF case as an example using a small, supplied geometry table.
3. Defer flat ICU merge export, persistent storage, text editing, arbitrary source reordering, diff inference and compression work until a concrete consumer needs them. A single-stage ICU compatibility claim should specify valid index domains and units. It should not imply binary compatibility.

## 6. Verification

### Required cases

Keep these as hand-reviewed examples independent of the implementation. Every number is in the declared unit, and ranges of content exclude the upper endpoint.

| Case | Record or steps | Expected observation |
|---|---|---|
| Empty | No records, both lengths zero | Only cut 0. Empty content. No events. |
| Equal size | Replace(2, 2) | Cut 1 permits {0, 1, 2}. Neither unit is certified copied. |
| Equal size, separate events | Replace(1, 1), Replace(1, 1) | Cut 1 is pinned to 1. Coarse display can group the two changes. |
| Atomic insertion | Keep(1), Insert(2), Keep(1) | Cut 1 permits {1, 3}. Forward content [0, 2) reaches [0, 1) and [3, 4). |
| Deletion | Keep(1), Delete(2), Keep(1) | Cuts 1, 2 and 3 all land on 1. Source [1, 3) has no surviving units. Reverse cut 1 permits {1, 3}. |
| Edges | Insert(1), Keep(1), Insert(2) | Cut 0 permits {0, 1}. Cut 1 permits {2, 4}. |
| Lost choice | Replace(2, 3) then Delete(3) | Interior cut first permits {0, 1, 2, 3}, then just {0}. Two events remain. |
| Partial loss | Replace(1, 2) then Delete(1), Keep(1) | The source unit can reach both a deletion and the surviving output. Neither path proves a copy. |
| No resurrection | Delete(1) then Insert(1) | Original unit has no surviving path. Final unit starts at the insertion, even if the bytes match. |
| Transient text | Insert(1) then Delete(1) | Empty endpoint content. Preserve both events. |
| Overlap | `ab` → `aXY` → `ZY` | `Y` cannot trace to `a`. Both final units can trace to `b`. |
| Regrouping | `ab` → `b` → `xb` → `Z` | Both groupings return forward cut sets {0, 1}, {0, 1}, {1}, in order. Reverse sets are {0, 1}, {2}. |
| Buffer subdivision | One Insert(2) buffered as lengths 1 and 1 | Source cut 0 permits {0, 2}. Two separate insertions permit {0, 1, 2}. |
| Explicit alignment | Aligned(2) with absent derivation | Interior cut 1 maps to 1. The structural diagonal remains and the producer denies derivation. |
| Evidence scope | Replace(2, 2) with known block derivation | Every candidate pair remains opaque. No unit pair inherits certainty. |
| Metadata independence | Attach, remap or discard a typed payload | Same events, geometric queries and structural evidence. |
| Overlapping metadata | The first and last stages supply different values under one key | Both groupings reject the unresolved conflict. |
| Competing routes | Known opaque expansion, three distinct aligned derivation claims, known opaque contraction | Retain all three label pairs. The unit report is unknown. |
| Split query | Divide a range at any in-range cut, including its ends | Union the labelled results of both parts to recover the full trace. |
| Mismatch | Equal lengths but different intermediate keys | Reject. No result and no mutation of operands. |

### What Lean checks

The [Lean project](../lean/README.md) uses Lean 4.36.0 and its standard library. Paths below are relative to the `lean/` directory. Start with `Marque/Cases.lean` for examples, `Marque/Summary.lean` for the algebra and `Marque/Coverage.lean` for the combined theorem. For reconstruction start with `Marque/Inverse.lean` and the demonstrations in `Examples.lean`. All names below are in the `Marque` namespace.

**Central theorem.** For any finite, well-formed history tree `t`, let `s` be the endpoint observations read from its materialized table. The theorem `contract` establishes all five statements together.

1. `s` gives exactly the answers obtained by interpreting the original sequence of steps.
2. Every input unit reaches an output or a loss. Every output has an input or an introduced origin. Both outcomes can coexist through different opaque routes.
3. Every non-opaque input/output link has unique endpoints and a unique label at those endpoints. Neither endpoint can also be explained by a loss or an introduction on its respective side.
4. Every forward cut has at least one allowed destination. Earlier and later source cuts admit placements to the corresponding side of any witness.
5. Reverse cuts have the same guarantees, under their own placement rules.

| Scope | Checked result | Key declarations |
|---|---|---|
| Composition | Associativity and both identities for forward cuts, reverse cuts, labelled links, introductions and losses together. The proof holds for arbitrary typed summaries. | `Summary.assoc`, `Summary.id_left`, `Summary.id_right`, `Paths.assoc` |
| History | Reparenthesization preserves the entire ordered sequence of steps. All trees with the same sequence give the same answers. A correct cache can replace its subtree in context. | `Chain.append_assoc`, `Tree.rotation`, `Tree.correct`, `Tree.regroup`, `cached_subtree` |
| Logical boundaries | Equivalent chunkings seal to the same insertion. Two distinct insertions expose their intervening cut. Deletion follows the dual rule. | `seal_invariant`, `no_new_anchor`, `atomic_insert`, `split_insert`, `distinct_insertions`, `deletion_reverse` |
| Bounds | Least and greatest choices exist and compose stage by stage in either direction. Equal extremes settle uniqueness. | `Tree.ordered`, `OrderedCuts.extremes`, `earliest_comp`, `latest_comp`, `unique_of_extremes` |
| Derivation | Known unit derivation needs a witness with known unit evidence all the way through. The four query outcomes are characterized exactly, including no report. | `Label.unitClaim_follow`, `Paths.certified_join`, `certified_exact`, `report_known`, `report_unknown`, `report_absent`, `report_none` |
| Reachability | Copy, precise alignment and structural support compose independently. A unit with no surviving path cannot reappear. The accounting and uniqueness laws lift from steps to trees. | `Paths.copies_join`, `Paths.precise_join`, `Paths.support_join`, `Paths.terminated`, `Tree.covered`, `Tree.isolated` |
| Spans | Restricting either endpoint keeps the same paired links. Splitting a query and unioning its answers loses no links. Loss and introduction queries compose along the selected paths. | `Span.same_pair`, `Span.empty_mask`, `Span.split_forward`, `Span.split_backward`, `Span.losses_comp`, `Span.introductions_comp` |
| Discarding history | The finite table reproduces the semantic summary, including after later composition on either side. The theorem is about all endpoint queries. An event log cannot be recovered from the table. | `Table.join_correct`, `materialize_correct`, `discard_history`, `compact_in_context` |
| Limits | The overlapping replacement cannot be expressed as any one valid step. Two distinct histories with identical versions and tables refute a general history recovery function. | `Step.rectangular`, `Cases.no_single_step`, `Cases.same_endpoints`, `Cases.no_recovery` |
| Metadata | Agreement on intersecting keys determines whether a merge is defined, independently of grouping. A successful merge retains event order, lookup results and geometry. Mapping or removing payloads leaves structural answers intact. | `Payloads.accepts_rotation`, `History.attach_assoc`, `History.attach_refs`, `History.attach_lookup`, `History.map_keeps_answers`, `History.erase_keeps_events`, `History.erase_keeps_answers` |
| Canonical reconstruction | A terminating, executable right inverse on the image of materialization. The chosen history is globally minimal under the stated objective and first in the tie order. | `Synthesis.bucket_weight`, `Synthesis.bucket_complete`, `right_inverse`, `round_trip`, `minimum`, `first_at_minimum` |
| Bounded search | A miss excludes every witness at or below the budget. Success has a sharp threshold. Required links and cut tests can prune the search without changing the answer. | `through_none`, `through_sound`, `threshold`, `realizable_iff`, `Synthesis.accepts_iff`, `Synthesis.fast_eq` |
| Decoded relations | Raw list order and repeats can be standardized while preserving the relations. The two operations agree on the literal image. | `Table.repack_read`, `realizable_literal`, `byMeaning_correct`, `byMeaning_minimum`, `byMeaning_agrees` |
| Normal forms | Normalization characterizes endpoint equality. Joining representatives and normalizing again gives an associative operation. Unrestricted concatenation fails for every global section. | `normalize_iff`, `normalize_twice`, `together_assoc`, `compose_section`, `compose_assoc`, `no_additive_section`, `no_strict_section` |

**How to reproduce.** From the repository root, use the [pinned toolchain](../lean/lean-toolchain) and run

```sh
bash lean/check.sh
```

The [check script](../lean/check.sh) builds with warnings treated as failures, audits module coverage and axiom dependencies, compares the [exported test cases](../fixtures/README.md), runs the reconstruction examples and replays the project and its imports with Lean's own kernel. The allowed foundational axioms are `propext`, `Quot.sound` and `Classical.choice`.

**Proof boundary.** The input type requires matching intermediate spaces and complete length coverage. It assumes that the producer uses immutable identifiers and truthfully describes the edits. The model does not inspect the text, authenticate the keys, establish the correctness of original PDF geometry, or validate the host's understanding of a derivation claim. Original events remain in sequence. The reference table retains anonymous introduction and loss evidence. A future implementation still has to resolve named event paths and fragment ranges from the retained steps.

The executable table enumerates finite candidate pairs and labels. Use it on small fixtures. The proof gives no performance bound for a practical data structure. Input validation, overflow handling, UTF-8 boundary checks, balancing, lazy evaluation, cache implementation, compressed ranges and ICU interoperability remain implementation obligations. There is no Rust code in this specification.

### Verification strategy for the Rust implementation

**ICU differential tests.** Compare single-step iteration, lengths, offsets, changes-only output and the named ICU point policy against a pinned ICU4C build. A valid end cut is distinct from looking up a unit at the end. Use the original fixture boundaries and fresh, descending and alternating lookup orders. If a flat export ships, test its two-input output separately. The measured disagreements below are intentional differences for the main chain API.

**Independent model.** For short inputs, expand every unit and cut explicitly. Store sets of integer destinations, copy links, block links and local event endpoints. Compute queries by walking the small graph. Compare the optimized range representation against this model in both directions. Vary granularity, empty intermediate spaces, endpoint insertions and alternating growth and contraction. Keep the small exhaustive family in ordinary tests if timing permits. Reserve the larger ICU sweep for deliberate reproduction or a changed interoperability layer.

**Conformance to the proved model.** Start with the [shared fixtures](../fixtures/edits.json) that CI checks against the Lean model. For each accepted fixture compare the optimized queries against the exact table in both directions. Compare membership as well as extrema. Compare each pair of label values together. Check the event sequence and metadata independently before discarding history. For a future range algorithm, prove that expanding its answer yields exactly the specified finite relation.

**Laws to reject.** Arbitrary point round trips, preservation of every integer within two extremes, length equality implying unchanged content, and equal final bytes implying no changes all have counterexamples above. Even a cut next to an unchanged unit can have several placements because of an adjacent insertion.

## 7. ICU source review

Reference revision [Unicode ICU 79.1, ddc6b669](https://github.com/unicode-org/icu/tree/ddc6b66926bfac6036144ca9902992a0d6d50af9). The links below pin the actual files examined. The Java implementation is a useful cross-check of intent. Its merge algorithm and fixture closely follow the C++ versions, so the two are not independent evidence for the algebra.

| Source | What matters for the design |
|---|---|
| [Public record and iterator contract](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/common/unicode/edits.h#L25-L79) and [merge contract](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/common/unicode/edits.h#L477-L502) | Ordered transformations, length-only records and four iteration modes. Merge appends into a receiver and checks intermediate lengths. |
| [C++ storage and append](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/common/edits.cpp#L16-L208) | Packed 16-bit storage. A short record can encode up to 512 repeated changes for old lengths 1–6 and new lengths 0–7. Long lengths use trailing words. These are implementation choices. Preserve observable fine records before considering compression. |
| [C++ fine and coarse traversal](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/common/edits.cpp#L402-L654) | Logical records survive physical packing. Coarse mode joins adjacent changes. The replacement offset counts only changed output, separate from the full destination offset. |
| [Lookup and point conversion](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/common/edits.cpp#L656-L779) | A stateful iterator can search both ways. Unchanged positions translate by offset. A changed record's start maps to its start and strict interiors go to its end. Zero-source records at a cut are passed before looking up the next unit. At the endpoint the conversion returns the opposite total length. |
| [C++ merge](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/common/edits.cpp#L254-L400) and [Java merge](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4j/main/core/src/main/java/com/ibm/icu/text/Edits.java#L960-L1096) | Two fine iterators advance over the shared version. Unchanged spans can split. Overlapping changes accumulate until a usable boundary. The downstream iterator is read first at a tie. The implementation can emit records before a later length mismatch is detected. |
| [C++ core tests](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/test/intltest/strcase.cpp#L1066-L1204) | Exercise ignored no-ops, repeated short records, a 100,000-to-100,000 change, reset, copy and move. The lookup stress test constructs 200,000 keep/change pairs and traverses in both directions. |
| [C++ merge test](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/test/intltest/strcase.cpp#L1206-L1371) and [Java merge test](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4j/main/core/src/test/java/com/ibm/icu/dev/test/lang/UCharacterCaseTest.java#L1349-L1507) | One long fixture includes overlapping changes, cancellation, consecutive zero-width records, and insertions inside earlier changes. It pins insertion-first order, then checks appending further edits, empty appends and length mismatches in both directions. |
| [Shared reference checks](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/test/intltest/testutil.cpp#L83-L143) and [iterator checks](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/test/intltest/testutil.cpp#L166-L303) | An independent scan of expected records calculates point translations. Queries sample boundaries and interiors, probe outside the domain and switch direction to stress iterator state. |
| [UTF-16 casing](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/test/intltest/strcase.cpp#L1373-L1391), [UTF-8 casing](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/test/intltest/strcase.cpp#L1454-L1538) and [iterator examples](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/test/intltest/strcase.cpp#L1687-L1736) | Turkish lowercasing of capital I occupies different lengths in bytes and UTF-16. The documentation example pins fine and coarse positions independently. |
| [UTF-8 composition](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/test/intltest/tstnorm.cpp#L1576-L1648) and [decomposition](https://github.com/unicode-org/icu/blob/ddc6b66926bfac6036144ca9902992a0d6d50af9/icu4c/source/test/intltest/tstnorm.cpp#L1679-L1714) | Combining marks, Hangul and soft hyphens show why bytes, characters and visible glyphs must stay distinct. A soft hyphen can appear as a separate deletion or inside a wider change. |

The reviewed merge tests specify expected **pairwise** output. They do not establish that regrouping preserves index lookup, or that a composed result retains precise source attribution. The new tests should state those as separate questions.

## 8. Experimental record

### Direct observations from ICU4C

The measurements used Homebrew ICU4C 79.1 on macOS. Temporary probes called the public C++ API. No Rust implementation was involved. The main two-stream fixture from `TestMergeEdits` reproduced the expected fine records. Selected Turkish casing and UTF-8 normalization calls also matched their upstream fixtures. The review also covered the corresponding ICU4J source and tests. The Java code and the full upstream suite were outside the executed checks.

For the bounded enumeration, allow every source and destination length from 0 to 3 inclusive. Starting at (0, 0), extend a stream with any admissible change consuming m and producing n, except (0, 0). Also permit any positive keep that fits, except immediately after another keep. Retain every prefix as a complete stream at its current endpoint, including the empty stream. Distinguish equal-length changes from keeps and preserve adjacent changes.

The number of streams by source length (row) and destination length (column) is a useful reproducibility check.

| Length | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| 0 | 1 | 1 | 2 | 4 |
| 1 | 1 | 4 | 10 | 25 |
| 2 | 2 | 10 | 35 | 105 |
| 3 | 4 | 25 | 105 | 369 |

Join every compatible pair and triple on exact intermediate lengths. Each pairwise merge starts with a fresh empty receiver. Compare ordered fine records by kind and both lengths. For point comparisons use fresh fine iterators per sweep, query every cut including the end, and compare the resulting integer sequences. For reverse sequential lookup, run the downstream step first. The three-stage comparison evaluates the two different parenthesizations of ICU's merge.

| Measurement | Count |
|---|---:|
| Distinct normalized streams | 703 |
| Compatible pairs | 277,777 |
| Pairs where forward stage-by-stage lookup differs from merged lookup at some cut | 25,770 |
| Pairs where reverse stage-by-stage lookup differs from merged lookup at some cut | 108,259 |
| Compatible triples | 111,396,481 |
| Triples where grouping changes the fine stream | 7,063,100 |
| Triples where grouping changes at least one forward or reverse lookup | **3,555,157** |
| Of those, triples where both directions differ | 1,974,510 |

The enumeration gives every synthetic history equal weight. These counts cannot predict how often real documents exhibit the behavior. The pair rows can overlap. Among the 579 pairs in this domain without insertions or deletions, 25 still disagreed on forward lookup. The overlapping replacement example in §1 explains why.

### Separate check of the original placement rules

The earlier experiment also evaluated cut sets, structural unit associations and copy associations as finite relations. It used the same generation rule with each length bounded by **2**. This yields 66 streams, 2,450 pairs and 93,203 triples. For every triple the two groupings agreed on all three relations in both directions. The extremum shortcut matched the explicit sets. In 419 pairs at least one forward result contained a hole between its extremes.

This check exercises the mathematical definitions and the discrete insertion convention. It does not verify a Rust implementation, event storage, indexing performance or a future optimization. The Lean theorems in §6 cover unbounded finite histories and the explicit representation limits in §1.

The December measurements covered the earlier geometry and copy model. They do not measure the added aligned records or derivation semantics.
