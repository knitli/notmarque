# Publish marque 0.1.0

Start with a clean checkout of the reviewed commit on `main`. Confirm that
the name and version in `Cargo.toml` are the ones you intend to publish.

```sh
git status --short
cargo package --list --locked
cargo package --locked
cargo test --locked --manifest-path target/package/marque-0.1.0/Cargo.toml
cargo publish --dry-run --locked --registry crates-io
```

Check the file list for the license, README, library, tests and examples.
Adjust the package path if you use a different target directory or version.

Sign in to crates.io and authenticate Cargo with `cargo login` if needed.
When ready to release this version permanently, run

```sh
cargo publish --locked --registry crates-io
```

Confirm the [crate](https://crates.io/crates/marque) and
[API documentation](https://docs.rs/marque). If the command times out, check
the registry before retrying. Set up trusted publishing after the first release.
