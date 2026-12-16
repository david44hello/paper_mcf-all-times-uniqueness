# Verification Audit — MCFAllTimesUniquenessTauCeti

## Build and Axiom Receipts

- **Toolchain & Pinned Dependency:** `leanprover/lean4:v4.35.0` (`module` mode across all `.lean` files), pinned `TauCeti` rev `040e460d13a512f97280ca701265d75f71114490`.
- **Full Library Build (`lake build MCFAllTimesUniquenessTauCeti`):** `PASS` (`3338` jobs, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms; `6` `.lean` files = `1474` lines).
- **Axiom Audit (`lake env lean PrintAxioms.lean`):** All `30/30` mapped declarations report `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Independent Verification:** Fresh isolated offline build, native `leanchecker` replay on all modules, and independent axiom probes are recorded in the independent cold verification receipt.

## Tracked File SHA-256 Manifest

- `LICENSE` (`202` lines): `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`
- `README.md` (`16` lines): `b39fa0f7ffcb84e075033de0d1ed9c8f4a94f770dbfd30aa2d35737d2f435483`
- `lean_tauceti/.gitignore` (`5` lines): `604c7de6af9c26e7fd4da7ee92a536bd70963f688bb3b1e5bc899c6de3471592`
- `lean_tauceti/CLAIM_MAP.tsv` (`31` lines): `5a8a2121a36f56754881c57c867660ec6271c310f25cb1f84fd9664c3b880abe`
- `lean_tauceti/LICENSE` (`202` lines): `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`
- `lean_tauceti/MCFAllTimesUniquenessTauCeti/EndpointUpgrade.lean` (`469` lines): `79add14a3400297e78f9f5ae975c905c7989df8331b4444b741c52204e368e75`
- `lean_tauceti/MCFAllTimesUniquenessTauCeti/InterpolationAndHuisken.lean` (`544` lines): `5d593e32b44d526e67a8401df009fc3f39becadba8f36c7273ed581107f4b382`
- `lean_tauceti/MCFAllTimesUniquenessTauCeti/RiemannianNormalCoords.lean` (`184` lines): `f6d3ffe21b8280bb5f33dcd6b5b2dad7edb7db51d3e0a07c2acd1441e066afaf`
- `lean_tauceti/MCFAllTimesUniquenessTauCeti/SmoothCutoffsAndBarriers.lean` (`198` lines): `7577bcd5b3accf7dffe1ea57d84cf92de0b43a2688c0ab316db049c9d8bfc6e7`
- `lean_tauceti/MCFAllTimesUniquenessTauCeti.lean` (`7` lines): `027d81053aabce428ea094442c99698c4fda8fb4ef253017fa24e403b7dfc29a`
- `lean_tauceti/PrintAxioms.lean` (`72` lines): `9c95588c2eca9e7d166c7335d57bc61a4ecbecd62e78adb0ce4b9dec6e680e74`
- `lean_tauceti/README.md` (`17` lines): `47556efaec81131d61eda2faeca28bf017ebabedb4c8fe67cd56e059aaf4f648`
- `lean_tauceti/lake-manifest.json` (`129` lines): `3e3caa18928bfd237c7cbb93b1e5b799e575618d57bae2d7a6ce14a828e0ab2a`
- `lean_tauceti/lakefile.toml` (`18` lines): `a1363fcb71379697466e78cd85c8ada989a489b46b8726f2cd7ac9a45c0eb135`
- `lean_tauceti/lean-toolchain` (`1` lines): `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c`

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
