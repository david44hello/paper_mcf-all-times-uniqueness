# Verification Audit — MCFAllTimesUniqueness

## Frozen Statement Lock Manifest (`FROZEN_STATEMENTS_SHA256SUMS`)

- Manifest SHA-256: `b7d7e6e5d5f036b6d25a1f9eccb170e875a976631daf4df176501111fad47e2c` (`7/7 OK`)
- `lean/MCFAllTimesUniqueness/Defs/Core.lean`: `93f941f4f2c8817ecdef2ad61608582b534d97ef9738b76d46f6724d10e2848a`
- `comparator/Challenge.lean`: `72bf4a9fe3380ee6925fe389160bbca08888227b3c00ff0366bc82a6bb357ccc`
- `comparator/comparator.json`: `c8abf2b888acece3b3c8cb3b1e8088bffa48380f643c6a9a574866d05257ca0f`
- `lean/MCFAllTimesUniqueness.lean`: `9ed95c9fddc30378ab7daddaccfaf70ee979ca7f5be5d8b72ba1e7e0a735549a`
- `lean/PrintAxioms.lean`: `bb97df325914d4186cb3b3957d22313e42e87096da729140734bbdeffed8a041`
- `lean/CLAIM_MAP.tsv`: `3a1f7d52ed8cbce15f72459325456b2d3659fa58dac253e7c1bc815f67e77c69`
- Pre-proof frozen statement stub `lean/MCFAllTimesUniqueness/Paper/Statements.lean`: `3be09a70a2be394681750bcfb13fc0710f3ba894f938849d2a9c105d30b3b61b` (`16/16` exact signature parity against proved `Statements.lean` and `comparator/Challenge.lean` via `stmt_diff.py`).

## Build and Axiom Receipts

- **Toolchain:** `leanprover/lean4:v4.35.0` (`module` mode across all `.lean` files, Apache-2.0 header line 1 + `module` line 2).
- **Full Library Build (`lake build MCFAllTimesUniqueness`):** `PASS` (`2852` jobs, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms, `0` forbidden constructs; `4113` lines across `18` `lean/` `.lean` files, `4614` lines across `19` `.lean` files including `comparator/Challenge.lean`).
- **Axiom Audit (`lake env lean PrintAxioms.lean`):** All `16/16` mapped declarations have axiom lists that are subsets of `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Independent Verification:** Full cold rebuild from empty, native `leanchecker`, concurrent external kernel replay (`lean4lean`, `con-leche`, `con-ron`, bundled NanoDa, standalone `nanoda 0.4.32`, Lean default and paranoid), and sandboxed `lake comparator` (standard, `--paranoid`, and standalone `nanoda 0.4.32`) are recorded in the independent cold verification receipt.

## Source File SHA-256 Manifest

- `comparator/Challenge.lean` (`501` lines): `72bf4a9fe3380ee6925fe389160bbca08888227b3c00ff0366bc82a6bb357ccc`
- `lean/MCFAllTimesUniqueness.lean` (`5` lines): `9ed95c9fddc30378ab7daddaccfaf70ee979ca7f5be5d8b72ba1e7e0a735549a`
- `lean/MCFAllTimesUniqueness/Defs/Core.lean` (`370` lines): `93f941f4f2c8817ecdef2ad61608582b534d97ef9738b76d46f6724d10e2848a`
- `lean/MCFAllTimesUniqueness/Paper/Statements.lean` (`533` lines): `a396fd4692a4ff615a1e89d89919685155e3d20a2dd80e390d1891f61a78b4b8`
- `lean/MCFAllTimesUniqueness/Proofs/ChebyshevPrefix.lean` (`106` lines): `09c1c11f72f474fb35f59fd793f43b3fcc40bb6e8203864ae44b350d1f1a766e`
- `lean/MCFAllTimesUniqueness/Proofs/ConsistencyWitnesses.lean` (`257` lines): `0703f48cb1c89addc90db4e91f6282a9d4bd3206e29e1d32e9b8446554d17150`
- `lean/MCFAllTimesUniqueness/Proofs/CurvedGluing.lean` (`139` lines): `1f8a3719ec7306a201b5654a1f5a01d672b089d67d6941be7ad2ab7e853a4ec7`
- `lean/MCFAllTimesUniqueness/Proofs/CurvedRates.lean` (`100` lines): `42bbebda39402963cb0d33cd1200b377f512c907d4f148ad981a42ba2893a0d7`
- `lean/MCFAllTimesUniqueness/Proofs/DelayedLyapunov.lean` (`358` lines): `641c71548f93018ab174c6ee22770a85ebb1d35b6f9b67e9c4ed63fdb5e390ae`
- `lean/MCFAllTimesUniqueness/Proofs/DelayedRates.lean` (`53` lines): `90c96323554cf29a2e54325fca7f71ff829ae09f02c64c9ee9c498f7dd22ed8d`
- `lean/MCFAllTimesUniqueness/Proofs/EmptyCollarBrakke.lean` (`146` lines): `c7ce15ab8f6bc522ebc821d29d5b27114dc735e07d9f254811e5d95db6e9e0e1`
- `lean/MCFAllTimesUniqueness/Proofs/GaussianTails.lean` (`193` lines): `5b8ea76e6adf15b65aaa5dd4ba15de269ec4f1fbc2e99a1fe48c16e7658458d0`
- `lean/MCFAllTimesUniqueness/Proofs/MainAssemblies.lean` (`643` lines): `d9cab3934efd739bb5692a6edd93cf840398170797bb027ebafe22af051d39e0`
- `lean/MCFAllTimesUniqueness/Proofs/PrefixEstimates.lean` (`233` lines): `16efeff3f1c355f3b0ce64f70ce08707c383f86b09199489a677b2f7aa51b811`
- `lean/MCFAllTimesUniqueness/Proofs/PseudolocBarriers.lean` (`356` lines): `dd232ab69912a5a2243fc21363271d9aa4fef8edc5f873e767b9290e48b41602`
- `lean/MCFAllTimesUniqueness/Proofs/RadiusEstimates.lean` (`298` lines): `d52a4833bc6d1257fa3c6c9d1e2dd50a421d62bd611ba2dd6388c55c23f9863a`
- `lean/MCFAllTimesUniqueness/Proofs/SlabComparison.lean` (`107` lines): `64866c8215e14b2db6805c47682af11de9dc0204ad2fcc517032a67c8ba576fe`
- `lean/MCFAllTimesUniqueness/Proofs/Slices.lean` (`174` lines): `1dbaab509f279479b578afd6078619f51359c932887889676f0d3b5cf2025e4f`
- `lean/PrintAxioms.lean` (`42` lines): `bb97df325914d4186cb3b3957d22313e42e87096da729140734bbdeffed8a041`

## Scope Summary

- **`8` `UNCONDITIONAL-CORE` declarations:** Proved directly in Pure Mathlib with zero custom axioms across `Proofs/GaussianTails.lean`, `Proofs/PseudolocBarriers.lean`, `Proofs/SlabComparison.lean`, `Proofs/ChebyshevPrefix.lean`, `Proofs/DelayedRates.lean`, `Proofs/EmptyCollarBrakke.lean`, `Proofs/CurvedGluing.lean`, `Proofs/CurvedRates.lean` (plus shared engines `DelayedLyapunov.lean`, `PrefixEstimates.lean`, `RadiusEstimates.lean`, `Slices.lean`).
- **`2` `CONSISTENCY-WITNESS` declarations (`nv_individual_mcf_interfaces`, `nv_joint_mcf_interface`):** Constructive inhabitance witnesses on a coherent regular model (`Proofs/ConsistencyWitnesses.lean`).
- **`6` `CONDITIONAL-DEDUCTION` declarations (`PROVED GIVEN`):** Top-level assemblies for Theorems 1.1–1.4, Proposition 4.1, and the Sections 2–7 pipeline (`Proofs/MainAssemblies.lean`, re-exported by `Paper/Statements.lean`) over explicit typed interfaces in `Defs/Core.lean`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
