# Release marque

The [Release workflow](https://github.com/knitli/notmarque/actions/workflows/release.yml)
runs on request. Merges, tags and GitHub Releases never publish the crate.

1. Update the version in `Cargo.toml`. Run `cargo check` to update `Cargo.lock`.
   Run `cargo check --tests --manifest-path ci/Cargo.toml` to update `ci/Cargo.lock`.
   Review the file list with `cargo package --list --locked`.
2. Merge the manifest and both lockfiles through the queue.
   Wait for both **CI** and **Lean** to pass on `main`.
3. Open **Actions** → **Release** → **Run workflow**. Select `main` and enter
   the exact version without a `v` prefix, for example `0.1.1`.
4. Leave **Publish to crates.io** unchecked for a dry run. To release the
   version, check the box before you select **Run workflow**.
5. Confirm the version on [crates.io](https://crates.io/crates/marque) and
   [docs.rs](https://docs.rs/marque). If the upload times out, check crates.io
   before retrying.

Each run uses the commit selected at dispatch. The workflow checks the version,
runs the tests and performs a Cargo dry run. Only the publish job requests a
temporary token. Keep the crates.io trusted publisher set to `knitli/notmarque`,
workflow `release.yml` and environment `cargo`.
