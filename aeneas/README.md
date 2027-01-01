# Checking Rust with Aeneas

The **Aeneas** job in the [Lean workflow](../.github/workflows/lean.yml) uses Charon to extract selected functions from the checkout. Aeneas translates each into Lean in an empty directory. Each proof checks the newly generated code. The separate **Lean checks** job verifies the reference model and its fixtures.

## What triggers a run

[The selector](scope.sh) compares the PR merge result, merge group or push to its base. Manual runs and unavailable bases always run the applicable check.

- Changes to Rust sources, Cargo manifests and lockfiles, Cargo configuration, Rust or Lean toolchains, Lake configuration, the workflow or this directory's verification files trigger Aeneas. The top-level `tests/`, `benches/` and `examples/` directories are excluded from Rust source selection.
- With production bindings, changes to `lean/Marque.lean` or `lean/Marque/` also recheck every binding. A helper change can affect an entry point in another file.
- Other changes run the inexpensive selector tests and skip tool installation. The reference fixtures have their own check.

Before there is Rust source, the smoke test creates a temporary Cargo library, proves its Boolean identity function, then inverts the result in Rust and repeats extraction. The proof must reject the changed result. **A smoke test establishes no production coverage.**

## Register the first production function

In the same change as the first library source, commit the Cargo lockfile and add a row to [targets](targets) with three whitespace-separated fields. For example, a package named `sample` could register

```text
sample crate::evidence::follow Follow.lean
```

Add the proof file here. Each row gets its own `Extracted` module and namespace. Import `Extracted` and the Lean specification you need. State a top-level theorem named `refines` about the generated function, including how the Rust result represents the model's answer. See [Smoke.lean](Smoke.lean) for the minimal shape.

[The audit](Audit.lean) checks that the theorem was declared by the proof file, its statement mentions a generated declaration, and its transitive axiom dependencies stay within the same three foundational axioms as the model. Review the statement for the intended function, preconditions, and success or error guarantee. Coverage is limited to the registered theorems. Adding Rust source with an empty registry fails the job.

## Run locally

From the repository root, `bash aeneas/test-scope.sh` tests selection without downloading tools. On Linux x86-64 with rustup, Git, Bash and the [pinned Lean toolchain](../lean/lean-toolchain) on PATH, run

```sh
tools=$(mktemp -d)
bash aeneas/install.sh "$tools/aeneas"
bash aeneas/check.sh "$tools/aeneas"
```

[The installer](install.sh) verifies the public Aeneas archive and bundled Charon revision. Update the archive digest, compiler nightly and Lean version together when changing the [upstream release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.11-0a8562f). The Lean model itself still needs only the standard library.
