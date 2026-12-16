# MCFAllTimesUniquenessTauCeti (Lean 4 Companion)

Lean `v4.35.0` (`module` mode, pinned `TauCeti` rev `040e460d13a512f97280ca701265d75f71114490`) unconditional Step-2 companion formalizing 30 theorems across `RiemannianNormalCoords.lean`, `SmoothCutoffsAndBarriers.lean`, `EndpointUpgrade.lean`, and `InterpolationAndHuisken.lean` (zero custom axioms, zero conditional schemes, zero `sorry`).

See `CLAIM_MAP.tsv` for the 30-row theorem-to-paper table and `AUDIT.md` for build and file-hash receipts.

## How to Verify

With Lean `v4.35.0` (`elan`) and the pinned `TauCeti` (`040e460d`) + Mathlib `v4.35.0` packages available in `.lake/packages`, run from `lean_tauceti/`:

```sh
lake build MCFAllTimesUniquenessTauCeti && lake env lean PrintAxioms.lean
```

A clean run completes with exit code `0`, zero errors, zero warnings, zero `sorry`, and prints only subsets of `[propext, Classical.choice, Quot.sound]` for all 30 declarations.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
