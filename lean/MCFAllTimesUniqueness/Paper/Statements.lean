-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Defs.Core
import MCFAllTimesUniqueness.Proofs.GaussianTails
import MCFAllTimesUniqueness.Proofs.PseudolocBarriers
import MCFAllTimesUniqueness.Proofs.SlabComparison
import MCFAllTimesUniqueness.Proofs.ChebyshevPrefix
import MCFAllTimesUniqueness.Proofs.DelayedRates
import MCFAllTimesUniqueness.Proofs.EmptyCollarBrakke
import MCFAllTimesUniqueness.Proofs.CurvedGluing
import MCFAllTimesUniqueness.Proofs.CurvedRates
import MCFAllTimesUniqueness.Proofs.ConsistencyWitnesses
import MCFAllTimesUniqueness.Proofs.MainAssemblies

/-!
# Frozen Main Statements for `MCFAllTimesUniqueness`

Single-writer theorem surface (`16` Comparator declarations: `8` unconditional pure-Mathlib core
engines, `2` constructive non-vacuity witnesses, `6` conditional main-theorem and pipeline
assemblies) for *Tangent Flows Are Unique at All Singular Times in Surface Mean Curvature Flow*.
-/

public section

open scoped Topology ENNReal MeasureTheory

namespace MCFAllTimesUniqueness

/-! ### Part 1: 8 Unconditional Pure-Mathlib Core Engines -/

/-- Lemma 2.1, Lemma 5.1(3), and Lemma 7.1: localized monotonicity completing-the-square absorption,
the annulus exponential gap `9/64 > 1/10`, exact sharp Euclidean cutoff-free Gaussian tail bound
`(Λ/π)(1 + 9/(64t)) e^{-9/(64t)}`, general rescaled Gaussian tail bound, polynomial Gaussian
moments, and uniform interior curvature absorption for arbitrary Borel measures obeying a quadratic
area-ratio bound. -/
theorem lem_2_1_loc_mono_algebra_and_gaussian_tails :
    (∀ (H xPerp gChi : Vec3) (χ ρ Δ : ℝ), 0 ≤ χ → 0 ≤ ρ → 0 < Δ →
      4 * χ * ρ * inner ℝ gChi (H + (1 / (2 * Δ)) • xPerp) ≤
        (1 / 2) * χ ^ 2 * ρ * ‖H + (1 / (2 * Δ)) • xPerp‖ ^ 2 + 8 * ρ * ‖gChi‖ ^ 2) ∧
    (∀ k : ℕ, ∃ C_k : ℝ, 0 < C_k ∧ ∀ s : ℝ, 0 < s →
      s ^ (-(k : ℤ)) * Real.exp (-(9 / 64 : ℝ) / s) ≤ C_k * Real.exp (-(1 / 10 : ℝ) / s)) ∧
    (∀ (μ : MeasureTheory.Measure Vec3) (y : Vec3) (Λ : ℝ),
      0 ≤ Λ → HasQuadAreaBoundAt μ y Λ →
      (∀ t : ℝ, 0 < t →
        ∫⁻ z in {z : Vec3 | (3 / 4 : ℝ) ≤ ‖z - y‖},
          ENNReal.ofReal ((4 * Real.pi * t)⁻¹ * Real.exp (-‖z - y‖ ^ 2 / (4 * t))) ∂μ ≤
            ENNReal.ofReal ((Λ / Real.pi) * (1 + 9 / (64 * t)) * Real.exp (-9 / (64 * t)))) ∧
      (∀ R : ℝ, 0 ≤ R →
        ∫⁻ x in {x : Vec3 | R ≤ ‖x - y‖},
          ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / 4)) ∂μ ≤
            ENNReal.ofReal (Λ * (4 + R ^ 2) * Real.exp (-R ^ 2 / 4))) ∧
      (∀ Δ : ℝ, 0 < Δ →
        ∫⁻ z, ENNReal.ofReal
          ((‖z - y‖ ^ 2 / Δ) * ((4 * Real.pi * Δ)⁻¹ * Real.exp (-‖z - y‖ ^ 2 / (4 * Δ)))) ∂μ ≤
            ENNReal.ofReal ((8 * Λ) / Real.pi))) ∧
    (∀ m : ℕ, ∃ C_m : ℝ, 0 < C_m ∧
      ∀ (μ : MeasureTheory.Measure Vec3) (y : Vec3) (Λ : ℝ),
        0 ≤ Λ → HasQuadAreaBoundAt μ y Λ →
        ∫⁻ x, ENNReal.ofReal (‖x - y‖ ^ (2 * m) * Real.exp (-‖x - y‖ ^ 2 / 4)) ∂μ ≤
          ENNReal.ofReal (C_m * Λ)) :=
  lem_2_1_loc_mono_algebra_and_gaussian_tails_proved

/-- Theorem 1.1 (Section 3): density-gap multiplicity-one rigidity, intrinsic point-picking
parabolic-ball curvature bound, curved speed-5 strict shrinking-sphere barrier speed inequality,
macro-cone and tangent-ball confinement from speed-5 sphere avoidance, and `o(√t)` height
refinement via `K = min(ε^{-1/2}, (4δ)^{-1})`. -/
theorem thm_1_1_density_gap_point_picking_and_barriers :
    (∀ (isShrinker : ℝ → Prop) (k : ℕ) (Θ εW : ℝ),
      1 ≤ k → 0 < εW → εW < 1 / 2 → isShrinker Θ → 1 ≤ Θ →
      (k : ℝ) * Θ < 1 + εW →
      (∀ Θ' : ℝ, isShrinker Θ' → Θ' < 1 + εW → Θ' = 1) →
      k = 1 ∧ Θ = 1) ∧
    (∀ (M ρ lam_i : ℝ), 0 < M → 0 < ρ → ρ ≤ 1 / 4 → 0 ≤ lam_i → M / 2 ≤ ρ * lam_i →
      M / 2 ≤ lam_i * ρ ∧ 2 * M ≤ lam_i ∧
      ∀ (dY KY : ℝ), ρ / 2 ≤ dY → 0 ≤ KY → dY * KY ≤ M → KY ≤ 4 * lam_i) ∧
    (∀ C_g : ℝ, 0 ≤ C_g → ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ (η ρ : ℝ),
      0 ≤ η → η ≤ η₁ → 0 < ρ → ρ ≤ 1 / 2 →
      (2 + C_g * η) / ρ + C_g * η ≤ (11 / 5 : ℝ) / ρ ∧
      (11 / 5 : ℝ) / ρ < (12 / 5 : ℝ) / ρ ∧
      (12 / 5 : ℝ) / ρ ≤ (1 - C_g * η) * (5 / (2 * ρ))) ∧
    (∀ (f₀ : Vec3 → ℝ) (p : Vec3) (ε t : ℝ),
      0 < ε → ε ≤ 1 / 2 → 0 < t →
      (∀ w' : Vec3, |f₀ w' - f₀ p| ≤ ε * Real.sqrt (horizNormSq w' p)) →
      (∀ (c : Vec3) (ρ : ℝ), 0 < ρ → 5 * t < ρ ^ 2 →
        (∀ w' : Vec3, ρ ^ 2 < horizNormSq w' c + (f₀ w' - c 2) ^ 2) →
        ρ ^ 2 - 5 * t ≤ horizNormSq p c + (p 2 - c 2) ^ 2) →
      |p 2 - f₀ p| ≤ Real.sqrt (5 * (1 + ε ^ 2) * t) ∧
      ∀ K : ℝ, 4 ≤ K → K * Real.sqrt t ≤ 1 / 4 →
        |p 2 - f₀ p| ≤ (2 * K * ε + 5 / K) * Real.sqrt t) ∧
    (∀ υ : ℝ, 0 < υ → υ < 1 / 4 → ∃ ε₁ δ₁ : ℝ, 0 < ε₁ ∧ 0 < δ₁ ∧
      ∀ (ε δ t f₀w z₃ : ℝ), 0 < ε → ε ≤ ε₁ → 0 < δ → δ ≤ δ₁ →
        0 < t → t ≤ δ ^ 2 → |f₀w| ≤ ε * δ →
        (∀ K : ℝ, 4 ≤ K → K ≤ 1 / (4 * Real.sqrt t) →
          |z₃ - f₀w| ≤ (2 * K * ε + 5 / K) * Real.sqrt t) →
        |z₃| < υ * δ) :=
  thm_1_1_density_gap_point_picking_and_barriers_proved

/-- Proposition 4.1 (Section 4) and Section 5 parameter propagation: diverging per-slab spatial
margin `Δ_R = μ R / (2 J)`, multi-slab retained radius `R_J > (1 - 3μ/4) R > (1 - μ) R`,
overlapping positive-time slab-junction lag `t_lag = max(0, t - h/2)`, and rescaled propagation
factor `(1 - 2ζ) e^{Δ/2} > Q`. -/
theorem prop_4_1_diverging_slab_margins_and_junctions :
    (∀ (U μ h A₀ : ℝ), 0 < U → U < 1 → 0 < μ → μ < 1 → 0 < h → 0 < A₀ →
      let J : ℕ := Nat.ceil (U / h)
      1 ≤ J ∧
      (∀ R : ℝ, 4 * (J : ℝ) * A₀ / μ < R →
        let Δ_R : ℝ := μ * R / (2 * (J : ℝ))
        A₀ + Δ_R < μ * R / (J : ℝ) ∧
        (1 - 3 * μ / 4) * R < R - (J : ℝ) * (A₀ + Δ_R) ∧
        (1 - μ) * R < (1 - 3 * μ / 4) * R) ∧
      Filter.Tendsto (fun R : ℝ => μ * R / (2 * (J : ℝ))) Filter.atTop Filter.atTop ∧
      (∀ tStar : ℝ, 0 < tStar → tStar < U → ∀ t ∈ Set.Icc tStar U,
        min tStar (h / 2) ≤ t - max 0 (t - h / 2) ∧
        t - max 0 (t - h / 2) ≤ h / 2 ∧
        0 ≤ max 0 (t - h / 2) ∧ max 0 (t - h / 2) < t)) ∧
    (∀ (ζ Q R_j R_next Δ ε_weak : ℝ),
      0 < ζ → ζ < 1 / 10 → 1 < Q → Q < (1 - 2 * ζ) * Real.exp (2 / 5) →
      0 < R_j → R_next ≤ Q * R_j → 4 / 5 ≤ Δ → Δ ≤ 6 / 5 → 0 < ε_weak →
      Q * R_j < (1 - 2 * ζ) * Real.exp (Δ / 2) * R_j ∧
      R_next < (1 - 2 * ζ) * Real.exp (Δ / 2) * R_j ∧
      Real.exp (Δ / 2) * (ε_weak / (4 * Real.exp 1)) ≤ ε_weak / 4) :=
  prop_4_1_diverging_slab_margins_and_junctions_proved

/-- Section 5: measure-theoretic Chebyshev selection on full-measure regular slices, consecutive
slice spacing, delayed-radius closed-form characterization, unconditional pure-Mathlib proof of
finite-prefix summability and global summability, and finite-stopping-time bootstrap arithmetic. -/
theorem sec_5_chebyshev_regular_slice_and_prefix_summability :
    (∀ (Treg : Set ℝ) (d : ℝ → ℝ) (j : ℕ) (a : ℝ),
      0 ≤ a → Measurable d → (∀ τ, 0 ≤ d τ) →
      MeasureTheory.volume (Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) \ Treg) = 0 →
      (∫⁻ τ in Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5), ENNReal.ofReal ((d τ) ^ 2) ≤
        ENNReal.ofReal (a ^ 2)) →
      ∃ τ ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) ∩ Treg,
        d τ ≤ Real.sqrt 5 * a ∧ (a = 0 → d τ = 0)) ∧
    (∀ (j : ℕ) (τ₁ τ₂ : ℝ),
      τ₁ ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) →
      τ₂ ∈ Set.Icc (((j + 1 : ℕ) : ℝ) + 1 / 5) (((j + 1 : ℕ) : ℝ) + 2 / 5) →
      4 / 5 ≤ τ₂ - τ₁ ∧ τ₂ - τ₁ ≤ 6 / 5 ∧
      1 - Real.exp (-(1 / 5 : ℝ)) ≤ 1 - Real.exp (-(τ₂ - τ₁)) ∧
      1 - Real.exp (-(τ₂ - τ₁)) ≤ 1 - Real.exp (-2)) ∧
    (∀ (Q R_in : ℝ) (a : ℕ → ℝ), 1 < Q → 0 < R_in → (∀ j, 0 ≤ a j) →
      (∀ j, delayedRadius Q R_in a j ≤ Q ^ j * R_in) ∧
      (∀ j i, i ≤ j → 0 < a i → delayedRadius Q R_in a j ≤ Q ^ (j - i) * rawSliceRadius (a i)) ∧
      (∀ j, delayedRadius Q R_in a j = Q ^ j * R_in ∨
        ∃ i ≤ j, 0 < a i ∧ delayedRadius Q R_in a j = Q ^ (j - i) * rawSliceRadius (a i))) ∧
    (∀ (θ η c Q R_in C : ℝ),
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      ∃ (C₆ δStar : ℝ), 0 < C₆ ∧ 0 < δStar ∧ δStar < 1 ∧
        (∀ (E : ℕ → ℝ) (n : ℕ), (∀ j, 0 ≤ E j) → Antitone E → E 0 ≤ δStar →
          DiscreteLojasiewiczPrefix E θ η Q R_in C n →
          ∑ j ∈ Finset.range (n + 1), stepAmplitude E j ≤
            2 * (C₆ * (E 0) ^ pExp θ c + BConst η c Q R_in)) ∧
        (∀ E : ℕ → ℝ, (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
          Filter.Tendsto E Filter.atTop (nhds 0) →
          DiscreteLojasiewiczAll E θ η Q R_in C →
          Summable (stepAmplitude E))) ∧
    (∀ L : ℝ, 2 < L → ∃ i : ℕ, ((i : ℝ) + 1 < L ∧ L ≤ (i : ℝ) + 2) ∧
      ∀ τ_i ∈ Set.Icc ((i : ℝ) + 1 / 5) ((i : ℝ) + 2 / 5), L - τ_i ≤ 9 / 5 ∧ L - τ_i < 2) :=
  sec_5_chebyshev_regular_slice_and_prefix_summability_proved

/-- Theorem 1.3(1)--(2) (Section 6.1--6.2): exponent calibration for every `p ∈ (0, θ)`,
delayed-radius polynomial energy decay `E(n) ≤ C n^{-1/(1-2p)}` without `log log τ` loss,
tail summability `S_m ≤ K m^{-p/(1-2p)}`, growing-aperture radius `R_j ≥ 2 c₀ √(log(j+2))`,
integral dissipation decay, Gagliardo--Nirenberg `C^k` exponent upgrade, and backward
parabolic-cone coordinate equivalence. -/
theorem thm_1_3_delayed_radius_and_polynomial_rates :
    (∀ θ p : ℝ, 0 < p → p < θ → θ < 1 / 2 →
      ∃ c η : ℝ, 0 < η ∧ η < c ∧ c < θ ∧ pExp θ c = p) ∧
    (∀ (E : ℕ → ℝ) (θ η c Q R_in C : ℝ),
      (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 → Filter.Tendsto E Filter.atTop (nhds 0) →
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      DiscreteLojasiewiczAll E θ η Q R_in C →
      ∃ (C_E K c₀ : ℝ), 0 < C_E ∧ 0 < K ∧ 0 < c₀ ∧
        (∀ n : ℕ, 1 ≤ n → E n ≤ C_E * (n : ℝ) ^ (-betaExp (pExp θ c))) ∧
        (∀ m : ℕ, 1 ≤ m →
          ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-gammaRateExp (pExp θ c))) ∧
        (∀ j : ℕ, 1 ≤ j →
          2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
            delayedRadius Q R_in (stepAmplitude E) j)) ∧
    (∀ (E : ℕ → ℝ) (d : ℝ → ℝ) (K γ : ℝ),
      0 < K → 0 < γ → Measurable d → (∀ τ, 0 ≤ d τ) →
      Summable (stepAmplitude E) →
      (∀ j : ℕ,
        ∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ENNReal.ofReal ((d s) ^ 2) ≤
          ENNReal.ofReal ((stepAmplitude E j) ^ 2)) →
      (∀ m : ℕ, 1 ≤ m → ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-γ)) →
      ∀ m : ℕ, 1 ≤ m →
        ∫⁻ s in Set.Ici (m : ℝ), ENNReal.ofReal (d s) ≤ ENNReal.ofReal (K * (m : ℝ) ^ (-γ))) ∧
    (∀ (v ck : ℝ → ℝ) (C₀ C_gn γ θ_gn ε : ℝ),
      0 < C₀ → 0 < C_gn → 0 < γ → 0 < θ_gn → θ_gn < 1 → θ_gn * γ ≤ ε →
      (∀ τ, 1 ≤ τ → 0 ≤ v τ) →
      (∀ τ, 1 ≤ τ → v τ ≤ C₀ * τ ^ (-γ)) →
      (∀ τ, 1 ≤ τ → ck τ ≤ C_gn * (v τ) ^ (1 - θ_gn)) →
      ∀ τ, 1 ≤ τ → ck τ ≤ (C_gn * C₀ ^ (1 - θ_gn)) * τ ^ (-γ + ε)) ∧
    (∀ (x₀ : Vec3) (t₀ R τStar c₀ : ℝ), 0 < R → 0 < c₀ →
      (∀ p ∈ backwardParabolicCone x₀ t₀ R (Real.exp (-τStar)),
        τStar < -Real.log (t₀ - p.2) ∧
        ‖Real.exp ((-Real.log (t₀ - p.2)) / 2) • (p.1 - x₀)‖ ≤ R) ∧
      ∃ τ₁ : ℝ, 1 < τ₁ ∧ ∀ τ : ℝ, τ₁ ≤ τ → 2 * R ≤ c₀ * Real.sqrt (Real.log τ)) :=
  thm_1_3_delayed_radius_and_polynomial_rates_proved

/-- Theorem 1.3(3) and Theorem 1.4(3) (Section 6.3 and Section 7.3): compact self-shrinker radius
lower bound `R_max ≥ 2`, `R_S = R_max + 1 ≥ 3`, fixed empty-collar containment of `2.4 r₁`
shrinking spheres in both Euclidean (speed-4) and curved (speed-5) metrics, and exact
measure-theoretic Brakke subtraction yielding pre-extinction equality on every measurable subset of
`B_{ρ₀}(x₀)` and post-extinction complete local emptiness. -/
theorem thm_1_3_empty_collar_and_brakke_subtraction :
    (∀ R_max : ℝ, 0 ≤ R_max → 0 ≥ 2 - R_max ^ 2 / 2 → 2 ≤ R_max ∧ 3 ≤ R_max + 1) ∧
    (∀ (x₀ : Vec3) (R_S r₁ : ℝ), 3 ≤ R_S → 0 < r₁ →
      (∀ q ∈ fixedClosedCollar x₀ R_S r₁,
        Metric.closedBall q ((12 / 5 : ℝ) * r₁) ⊆ emptySphericalShell x₀ R_S r₁) ∧
      (0 < (12 / 5 : ℝ) ^ 2 - 4 * (11 / 10 : ℝ) ∧
        0 < (12 / 5 : ℝ) ^ 2 - 5 * (11 / 10 : ℝ))) ∧
    (∀ (x₀ : Vec3) (t₀ t₂ ρ₀ M_S r₁ : ℝ)
      (ν muSigma : ℝ → MeasureTheory.Measure Vec3) (Dν DSigma : ℝ → ℝ),
      0 < r₁ → 0 < ρ₀ → t₀ ≤ t₂ → 0 ≤ M_S →
      (∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀, muSigma t ≤ ν t) →
      (∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀, ν t (Metric.ball x₀ ρ₀) ≠ ⊤) →
      ν (t₀ - r₁ ^ 2) (Metric.ball x₀ ρ₀) = muSigma (t₀ - r₁ ^ 2) (Metric.ball x₀ ρ₀) →
      (∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀, DSigma t ≤ Dν t) →
      (∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀,
        (ν t (Metric.ball x₀ ρ₀)).toReal - (ν (t₀ - r₁ ^ 2) (Metric.ball x₀ ρ₀)).toReal ≤ -Dν t) →
      (∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀,
        (muSigma t (Metric.ball x₀ ρ₀)).toReal - (muSigma (t₀ - r₁ ^ 2) (Metric.ball x₀ ρ₀)).toReal =
          -DSigma t) →
      (∀ t' ∈ Set.Icc t₀ t₂, ∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀,
        ν t' (Metric.ball x₀ ρ₀) ≤ ν t (Metric.ball x₀ ρ₀)) →
      (∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀,
        muSigma t (Metric.ball x₀ ρ₀) ≤ ENNReal.ofReal ((t₀ - t) * M_S)) →
      (∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀, ∀ E : Set Vec3, MeasurableSet E → E ⊆ Metric.ball x₀ ρ₀ →
        ν t E = muSigma t E) ∧
      (∀ t' ∈ Set.Icc t₀ t₂, ν t' (Metric.ball x₀ ρ₀) = 0)) :=
  thm_1_3_empty_collar_and_brakke_subtraction_proved

/-- Lemma 7.2 (Section 7.2): glued global Euclidean area-ratio constant `Λ_Eucl = 8Λ + C₀ Λ_S`,
uniform `R_j - 3` cutoff-collar and exponent shifts, capped-radius `R_j ≤ √(4 τ_j)` curvature
forcing dominance verifying literal single-slice transfer at `R_j' = R_j - 3`, and subadditivity of
`s ↦ s^{1-θ}` for `θ ∈ (0, 1/2)`. -/
theorem lem_7_2_gluing_radius_shift_and_curved_forcing :
    (∀ (Λ Λ_S C₀ R_j r : ℝ), 0 ≤ Λ → 0 ≤ Λ_S → 0 ≤ C₀ → 0 < R_j → 0 < r →
      (r ≤ R_j → 8 * Λ * r ^ 2 + C₀ * Λ_S * r ^ 2 = (8 * Λ + C₀ * Λ_S) * r ^ 2) ∧
      (R_j < r → 8 * Λ * R_j ^ 2 + C₀ * Λ_S * r ^ 2 ≤ (8 * Λ + C₀ * Λ_S) * r ^ 2)) ∧
    (∃ C_col : ℝ, 0 < C_col ∧ ∀ R : ℝ, 20 ≤ R →
      R ≤ (R - 2) ^ 2 - (R - 3) ^ 2 ∧
      (1 + R) ^ 2 * Real.exp (-(R - 2) ^ 2 / 8) ≤ C_col * Real.exp (-(R - 3) ^ 2 / 8)) ∧
    (∀ η R : ℝ, 0 < η → η < 1 → 12 / η ≤ R →
      (1 - η) * R ^ 2 ≤ (1 - η / 2) * (R - 3) ^ 2 ∧
      Real.exp (-(1 - η / 2) * (R - 3) ^ 2 / 8) ≤ Real.exp (-(1 - η) * R ^ 2 / 8)) ∧
    (∀ (R τ d_g C₅ C_col : ℝ), 20 ≤ R → R ≤ Real.sqrt (4 * τ) → 0 ≤ C₅ → 0 ≤ C_col →
      d_g ≤ Real.sqrt 5 * Real.exp (-R ^ 2 / 8) →
      Real.exp (-τ) ≤ Real.exp (-R ^ 2 / 4) ∧
      Real.exp (-R ^ 2 / 4) < Real.exp (-(R - 3) ^ 2 / 8) ∧
      2 * d_g + C₅ * Real.exp (-τ) + C_col * Real.exp (-(R - 3) ^ 2 / 8) ≤
        (2 * Real.sqrt 5 + C₅ + C_col) * Real.exp (-(R - 3) ^ 2 / 8)) ∧
    (∀ (θ a b c : ℝ), 0 < θ → θ < 1 / 2 → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (a + b + c) ^ (1 - θ) ≤ a ^ (1 - θ) + b ^ (1 - θ) + c ^ (1 - θ)) :=
  lem_7_2_gluing_radius_shift_and_curved_forcing_proved

/-- Lemma 7.3 and Theorem 1.4(3) (Section 7.3): exact capped delayed-radius recurrence for
`τ_shift ≥ 1 / (Q² - 1)`, curved metric forcing decay, unconditional curved finite-prefix length
bound and global summability, and curved polynomial energy/tail decay with growing-aperture
graphical radius in `(N³, g)`. -/
theorem lem_7_3_curved_capped_radii_and_curved_rates :
    (∀ (Q R_in τ_shift : ℝ) (a : ℕ → ℝ),
      1 < Q → 0 < R_in → 1 / (Q ^ 2 - 1) ≤ τ_shift → 0 < τ_shift → (∀ j, 0 ≤ a j) →
      (∀ j, curvedMaxRadius τ_shift (j + 1) ≤ Q * curvedMaxRadius τ_shift j) ∧
      (∀ j, cappedDelayedRadius Q R_in τ_shift a j =
        min (delayedRadius Q R_in a j) (curvedMaxRadius τ_shift j))) ∧
    (∃ C_f : ℝ, 0 < C_f ∧ ∀ (τ_shift : ℝ) (j : ℕ), 1 ≤ τ_shift →
      Real.sqrt (4 * (τ_shift + (j : ℝ) + 1)) * Real.exp (-(τ_shift + (j : ℝ))) ≤
        C_f * Real.exp (-τ_shift / 2)) ∧
    (∀ (θ η c Q R_in τ_shift C : ℝ),
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in →
      1 / (Q ^ 2 - 1) ≤ τ_shift → 0 < τ_shift → 0 < C →
      ∃ (C₆ δStar : ℝ), 0 < C₆ ∧ 0 < δStar ∧ δStar < 1 ∧
        (∀ (E : ℕ → ℝ) (n : ℕ), (∀ j, 0 ≤ E j) → Antitone E → E 0 ≤ δStar →
          CurvedDiscreteLojasiewiczPrefix E θ η Q R_in τ_shift C n →
          ∑ j ∈ Finset.range (n + 1), stepAmplitude E j ≤
            2 * (C₆ * (E 0) ^ pExp θ c + BConst η c Q R_in +
              (1 - Real.exp (-sigmaExp θ η c))⁻¹ * Real.exp (-sigmaExp θ η c * τ_shift))) ∧
        (∀ E : ℕ → ℝ, (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
          Filter.Tendsto E Filter.atTop (nhds 0) →
          CurvedDiscreteLojasiewiczAll E θ η Q R_in τ_shift C →
          Summable (stepAmplitude E))) ∧
    (∀ (E : ℕ → ℝ) (θ η c Q R_in τ_shift C : ℝ),
      (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 → Filter.Tendsto E Filter.atTop (nhds 0) →
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in →
      1 / (Q ^ 2 - 1) ≤ τ_shift → 0 < τ_shift → 0 < C →
      CurvedDiscreteLojasiewiczAll E θ η Q R_in τ_shift C →
      ∃ (C_E K c₀ : ℝ), 0 < C_E ∧ 0 < K ∧ 0 < c₀ ∧
        (∀ n : ℕ, 1 ≤ n → E n ≤ C_E * (n : ℝ) ^ (-betaExp (pExp θ c))) ∧
        (∀ m : ℕ, 1 ≤ m →
          ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-gammaRateExp (pExp θ c))) ∧
        (∀ j : ℕ, 1 ≤ j →
          2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
            cappedDelayedRadius Q R_in τ_shift (stepAmplitude E) j)) :=
  lem_7_3_curved_capped_radii_and_curved_rates_proved

/-! ### Part 2: 2 Constructive Non-Vacuity / Consistency Witnesses -/

/-- Constructive individual inhabitance of every typed external and bridge interface structure. -/
theorem nv_individual_mcf_interfaces :
    Nonempty WhiteEpsRegInput ∧
    Nonempty EH91InteriorInput ∧
    Nonempty (BK24AlmostRegularInput ℝ) ∧
    Nonempty OAI26StaticInput ∧
    Nonempty CurvedPseudolocAndComparisonBridge ∧
    Nonempty CompactShrinkerIsolationBridge ∧
    (∃ (bk : BK24AlmostRegularInput ℝ) (oai : OAI26StaticInput),
      Nonempty (EuclideanUniquenessBridge ℝ bk oai)) ∧
    (∃ oai : OAI26StaticInput, Nonempty (CurvedThreeManifoldBridge ℝ oai)) :=
  nv_individual_mcf_interfaces_proved

/-- Constructive simultaneous inhabitance of all typed interfaces on a single coherent regular
model, certifying mutual consistency of the full paper pipeline hypotheses. -/
theorem nv_joint_mcf_interface :
    ∃ (whi : WhiteEpsRegInput) (eh : EH91InteriorInput)
      (bk : BK24AlmostRegularInput ℝ) (oai : OAI26StaticInput)
      (pc : CurvedPseudolocAndComparisonBridge)
      (eu : EuclideanUniquenessBridge ℝ bk oai)
      (iso : CompactShrinkerIsolationBridge)
      (cm : CurvedThreeManifoldBridge ℝ oai),
      whi.isShrinkerDensity 1 ∧
      Filter.Tendsto (bk.M ∘ bk.φ) Filter.atTop (nhds bk.S) ∧
      Filter.Tendsto (cm.M ∘ cm.φ) Filter.atTop (nhds cm.S) ∧
      Filter.Tendsto pc.comparisonModulus (nhds 0) (nhds 0) ∧
      0 < eu.C_v ∧
      (∀ (m : ℕ) (ϑ : ℝ), 0 < ϑ → ϑ < 1 → ∃ C_m : ℝ, 0 < C_m ∧
        ∀ (s t : ℝ), 0 < s → 0 < t →
          eh.curvDerivNorm m s t ≤ C_m * (s⁻¹ + (Real.sqrt t)⁻¹) ^ (m + 1)) ∧
      iso.t₀ < iso.t₂ :=
  nv_joint_mcf_interface_proved

/-! ### Part 3: 6 Conditional Main-Theorem & Section-Pipeline Assemblies -/

/-- Theorem 1.1 and Lemma 2.1 (Conditional Assembly): curved weak-flow graphical pseudolocality,
density-gap multiplicity-one rigidity, `o(√t)` height refinement, and scale-invariant higher
derivative bounds Eq. (1.2). -/
theorem thm_1_1_curved_weak_pseudolocality
    (whi : WhiteEpsRegInput) (eh : EH91InteriorInput)
    (pc : CurvedPseudolocAndComparisonBridge) :
    (∀ (k : ℕ) (Θ : ℝ), 1 ≤ k → whi.isShrinkerDensity Θ →
      (k : ℝ) * Θ < 1 + whi.epsWhite → k = 1 ∧ Θ = 1) ∧
    (∃ ε₁ δ₁ : ℝ, 0 < ε₁ ∧ 0 < δ₁ ∧
      ∀ (ε δ t f₀w z₃ : ℝ), 0 < ε → ε ≤ ε₁ → 0 < δ → δ ≤ δ₁ →
        0 < t → t ≤ δ ^ 2 → |f₀w| ≤ ε * δ →
        (∀ K : ℝ, 4 ≤ K → K ≤ 1 / (4 * Real.sqrt t) →
          |z₃ - f₀w| ≤ (2 * K * ε + 5 / K) * Real.sqrt t) →
        |z₃| < pc.υ * δ) ∧
    (∀ (m : ℕ) (ϑ : ℝ), 0 < ϑ → ϑ < 1 → ∃ C_m : ℝ, 0 < C_m ∧
      ∀ (s t : ℝ), 0 < s → 0 < t →
        eh.curvDerivNorm m s t ≤ C_m * (s⁻¹ + (Real.sqrt t)⁻¹) ^ (m + 1)) :=
  thm_1_1_curved_weak_pseudolocality_proved whi eh pc

/-- Proposition 4.1 (Conditional Assembly): weak-flow uniform finite comparison over normalized
shrinker families with diverging per-slab margins `Δ_R = μ R / (2 J)`, overlapping positive-time
slab-junction smoothing yielding `t`-uniform derivative bounds on `[tStar, U]`, density-gap
rigidity, and Eq. (4.2) vanishing error modulus. -/
theorem prop_4_1_weak_uniform_comparison
    (whi : WhiteEpsRegInput) (eh : EH91InteriorInput)
    (pc : CurvedPseudolocAndComparisonBridge) :
    let J : ℕ := Nat.ceil (pc.U / pc.hSlab)
    1 ≤ J ∧
    (∀ R : ℝ, 4 * (J : ℝ) * pc.A0 / pc.μ < R →
      let Δ_R : ℝ := pc.μ * R / (2 * (J : ℝ))
      pc.A0 + Δ_R < pc.μ * R / (J : ℝ) ∧
      (1 - pc.μ) * R < R - (J : ℝ) * (pc.A0 + Δ_R)) ∧
    Filter.Tendsto (fun R : ℝ => pc.μ * R / (2 * (J : ℝ))) Filter.atTop Filter.atTop ∧
    (∀ (m : ℕ) (ϑ tStar : ℝ), 0 < ϑ → ϑ < 1 → 0 < tStar → tStar < pc.U →
      ∃ C_m : ℝ, 0 < C_m ∧ ∀ (s t : ℝ), 0 < s → t ∈ Set.Icc tStar pc.U →
        min tStar (pc.hSlab / 2) ≤ t - max 0 (t - pc.hSlab / 2) ∧
        t - max 0 (t - pc.hSlab / 2) ≤ pc.hSlab / 2 ∧
        eh.curvDerivNorm m s (t - max 0 (t - pc.hSlab / 2)) ≤
          C_m * (s⁻¹ + (Real.sqrt (min tStar (pc.hSlab / 2)))⁻¹) ^ (m + 1)) ∧
    (∀ (k : ℕ) (Θ : ℝ), 1 ≤ k → whi.isShrinkerDensity Θ →
      (k : ℝ) * Θ < 1 + whi.epsWhite → k = 1 ∧ Θ = 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (ε₀ lam R η_g : ℝ), 0 ≤ ε₀ → 0 ≤ lam → 0 < R → 0 ≤ η_g →
        ε₀ + lam + R⁻¹ + η_g < δ →
        pc.comparisonModulus (ε₀ + lam + R⁻¹ + η_g) < ε) :=
  prop_4_1_weak_uniform_comparison_proved whi eh pc

/-- Theorem 1.2 and Lemma 5.1 (Conditional Assembly): uniqueness of tangent flows at every singular
time in `ℝ³` for bounded almost-regular flows via full-measure Chebyshev regular-slice selection,
unconditional delayed-radius summability, full-family metric convergence `M(j) → S`, uniqueness of
every subsequential tangent limit `S' = S`, and pairwise all-endpoint Brakke measure uniqueness. -/
theorem thm_1_2_all_times_uniqueness_R3
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (bk : BK24AlmostRegularInput X) (oai : OAI26StaticInput)
    (eu : EuclideanUniquenessBridge X bk oai) :
    (∀ j : ℕ, ∃ τ ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) ∩ bk.Treg,
      bk.d τ ≤ Real.sqrt 5 * stepAmplitude bk.E j) ∧
    Summable (stepAmplitude bk.E) ∧
    Filter.Tendsto bk.M Filter.atTop (nhds bk.S) ∧
    (∀ (S' : X) (ψ : ℕ → ℕ), StrictMono ψ →
      Filter.Tendsto (bk.M ∘ ψ) Filter.atTop (nhds S') → S' = bk.S) ∧
    (∀ ν₁ ν₂ ν_S : ℝ → MeasureTheory.Measure Vec3,
      oai.isBrakkeTangent ν₁ → oai.isBrakkeTangent ν₂ → oai.isBrakkeTangent ν_S →
      (∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Iio (0 : ℝ)), ν₁ s = ν_S s) →
      (∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Iio (0 : ℝ)), ν₂ s = ν_S s) →
      ∀ s : ℝ, s < 0 → ν₁ s = ν₂ s) := by
  have hE4 := sec_5_chebyshev_regular_slice_and_prefix_summability_proved
  exact thm_1_2_all_times_uniqueness_R3_of hE4.1
    (fun θ η c Q R_in C hη hηc hcθ hθ hQ hR hC =>
      (hE4.2.2.2.1 θ η c Q R_in C hη hηc hcθ hθ hQ hR hC).choose_spec.choose_spec.2.2.2.2)
    bk oai eu

/-- Theorem 1.3(1)--(4) (Conditional Assembly): (1) backward parabolic-cone rescaled-time embedding
and growing-aperture dominance, (2) explicit polynomial convergence rates without `log log τ` loss
for energy, tail length, slice distance `dist (M m) S`, and `C^k(K_obs)` norms plus growing-aperture
radius on `B_{c₀ √(log τ)}(0)`, (3) full two-sided spacetime isolation and complete local extinction
of compact-shrinker singularities, and (4) uniqueness of every intrinsic asymptotic invariant
(conical links and cylindrical axes) of `S`. -/
theorem thm_1_3_rates_isolation_and_axes
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (bk : BK24AlmostRegularInput X) (oai : OAI26StaticInput)
    (eu : EuclideanUniquenessBridge X bk oai)
    (iso : CompactShrinkerIsolationBridge) :
    let p : ℝ := pExp oai.θ oai.c
    (∃ (C_E K C_obs c₀ : ℝ), 0 < C_E ∧ 0 < K ∧ 0 < C_obs ∧ 0 < c₀ ∧
      (∀ (x₀ : Vec3) (t₀ R τStar : ℝ), 0 < R →
        (∀ q ∈ backwardParabolicCone x₀ t₀ R (Real.exp (-τStar)),
          τStar < -Real.log (t₀ - q.2) ∧
          ‖Real.exp ((-Real.log (t₀ - q.2)) / 2) • (q.1 - x₀)‖ ≤ R) ∧
        ∃ τ₁ : ℝ, 1 < τ₁ ∧ ∀ τ : ℝ, τ₁ ≤ τ → 2 * R ≤ c₀ * Real.sqrt (Real.log τ)) ∧
      (∀ n : ℕ, 1 ≤ n → bk.E n ≤ C_E * (n : ℝ) ^ (-betaExp p)) ∧
      (∀ m : ℕ, 1 ≤ m →
        ∑' j : ℕ, stepAmplitude bk.E (m + j) ≤ K * (m : ℝ) ^ (-gammaRateExp p)) ∧
      (∀ m : ℕ, 1 ≤ m → dist (bk.M m) bk.S ≤ C_obs * (m : ℝ) ^ (-gammaRateExp p)) ∧
      (∀ j : ℕ, 1 ≤ j →
        2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
          delayedRadius eu.Q eu.R_in (stepAmplitude bk.E) j) ∧
      (∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C_kε : ℝ, 0 < C_kε ∧
        ∀ m : ℕ, 1 ≤ m → eu.ckNorm k m ≤ C_kε * (m : ℝ) ^ (-gammaRateExp p + ε))) ∧
    (2 ≤ iso.R_max ∧ 3 ≤ iso.R_max + 1 ∧
      (∀ t ∈ Set.Ico (iso.t₀ - iso.r₁ ^ 2) iso.t₀, ∀ E : Set Vec3,
        MeasurableSet E → E ⊆ Metric.ball iso.x₀ ((2 * (iso.R_max + 1) - 1 / 2) * iso.r₁) →
        iso.ν t E = iso.muSigma t E) ∧
      (∀ t' ∈ Set.Icc iso.t₀ iso.t₂,
        iso.ν t' (Metric.ball iso.x₀ ((2 * (iso.R_max + 1) - 1 / 2) * iso.r₁)) = 0)) ∧
    (∀ {α : Type*} (inv : X → α) (S' : X) (ψ : ℕ → ℕ), StrictMono ψ →
      Filter.Tendsto (bk.M ∘ ψ) Filter.atTop (nhds S') → inv S' = inv bk.S) := by
  have hE4 := sec_5_chebyshev_regular_slice_and_prefix_summability_proved
  have hE5 := thm_1_3_delayed_radius_and_polynomial_rates_proved
  exact thm_1_3_rates_isolation_and_axes_of
    (fun θ η c Q R_in C hη hηc hcθ hθ hQ hR hC =>
      (hE4.2.2.2.1 θ η c Q R_in C hη hηc hcθ hθ hQ hR hC).choose_spec.choose_spec.2.2.2.2)
    hE5.2.1 hE5.2.2.2.1 hE5.2.2.2.2 bk oai eu iso

/-- Theorem 1.4(1)--(3) and Lemmas 7.1--7.3 (Conditional Assembly): full-family tangent-flow
uniqueness in geodesic normal coordinates, quantitative slice distance decay, polynomial energy and
tail decay, growing-aperture graphicality, two-sided compact-shrinker isolation, unique intrinsic
asymptotic invariants, and pairwise all-endpoint Brakke uniqueness in complete bounded-geometry
Riemannian three-manifolds. -/
theorem thm_1_4_curved_three_manifold_uniqueness
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (oai : OAI26StaticInput)
    (cm : CurvedThreeManifoldBridge X oai)
    (iso : CompactShrinkerIsolationBridge) :
    let p : ℝ := pExp oai.θ oai.c
    Summable (stepAmplitude cm.E_tilde) ∧
    Filter.Tendsto cm.M Filter.atTop (nhds cm.S) ∧
    (∀ (S' : X) (ψ : ℕ → ℕ), StrictMono ψ →
      Filter.Tendsto (cm.M ∘ ψ) Filter.atTop (nhds S') → S' = cm.S) ∧
    (∃ (C_E K C_obs c₀ : ℝ), 0 < C_E ∧ 0 < K ∧ 0 < C_obs ∧ 0 < c₀ ∧
      (∀ n : ℕ, 1 ≤ n → cm.E_tilde n ≤ C_E * (n : ℝ) ^ (-betaExp p)) ∧
      (∀ m : ℕ, 1 ≤ m →
        ∑' j : ℕ, stepAmplitude cm.E_tilde (m + j) ≤ K * (m : ℝ) ^ (-gammaRateExp p)) ∧
      (∀ m : ℕ, 1 ≤ m → dist (cm.M m) cm.S ≤ C_obs * (m : ℝ) ^ (-gammaRateExp p)) ∧
      (∀ j : ℕ, 1 ≤ j →
        2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
          cappedDelayedRadius cm.Q cm.R_in cm.τ_shift (stepAmplitude cm.E_tilde) j)) ∧
    (∀ t' ∈ Set.Icc iso.t₀ iso.t₂,
      iso.ν t' (Metric.ball iso.x₀ ((2 * (iso.R_max + 1) - 1 / 2) * iso.r₁)) = 0) ∧
    (∀ {α : Type*} (inv : X → α) (S' : X) (ψ : ℕ → ℕ), StrictMono ψ →
      Filter.Tendsto (cm.M ∘ ψ) Filter.atTop (nhds S') → inv S' = inv cm.S) ∧
    (∀ ν₁ ν₂ ν_S : ℝ → MeasureTheory.Measure Vec3,
      oai.isBrakkeTangent ν₁ → oai.isBrakkeTangent ν₂ → oai.isBrakkeTangent ν_S →
      (∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Iio (0 : ℝ)), ν₁ s = ν_S s) →
      (∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Iio (0 : ℝ)), ν₂ s = ν_S s) →
      ∀ s : ℝ, s < 0 → ν₁ s = ν₂ s) := by
  have hE8 := lem_7_3_curved_capped_radii_and_curved_rates_proved
  exact thm_1_4_curved_three_manifold_uniqueness_of
    (fun θ η c Q R_in τ_shift C hη hηc hcθ hθ hQ hR hτge hτ hC =>
      (hE8.2.2.1 θ η c Q R_in τ_shift C hη hηc hcθ hθ hQ hR hτge hτ hC).choose_spec.choose_spec.2.2.2.2)
    hE8.2.2.2 oai cm iso

/-- End-to-end integration of Sections 2--7 connecting Theorems 1.1--1.4, Proposition 4.1, and
Lemmas 2.1, 5.1, 7.1--7.3 across both `ℝ³` and curved Riemannian three-manifolds `(N³, g)`. -/
theorem sec_2_to_7_end_to_end_mcf_uniqueness_pipeline
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (whi : WhiteEpsRegInput) (eh : EH91InteriorInput)
    (bk : BK24AlmostRegularInput X) (oai : OAI26StaticInput)
    (pc : CurvedPseudolocAndComparisonBridge)
    (eu : EuclideanUniquenessBridge X bk oai)
    (iso : CompactShrinkerIsolationBridge)
    (cm : CurvedThreeManifoldBridge X oai) :
    (∀ (k : ℕ) (Θ : ℝ), 1 ≤ k → whi.isShrinkerDensity Θ →
      (k : ℝ) * Θ < 1 + whi.epsWhite → k = 1 ∧ Θ = 1) ∧
    (∀ (m : ℕ) (ϑ tStar : ℝ), 0 < ϑ → ϑ < 1 → 0 < tStar → tStar < pc.U →
      ∃ C_m : ℝ, 0 < C_m ∧ ∀ (s t : ℝ), 0 < s → t ∈ Set.Icc tStar pc.U →
        eh.curvDerivNorm m s (t - max 0 (t - pc.hSlab / 2)) ≤
          C_m * (s⁻¹ + (Real.sqrt (min tStar (pc.hSlab / 2)))⁻¹) ^ (m + 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (ε₀ lam R η_g : ℝ), 0 ≤ ε₀ → 0 ≤ lam → 0 < R → 0 ≤ η_g →
        ε₀ + lam + R⁻¹ + η_g < δ →
        pc.comparisonModulus (ε₀ + lam + R⁻¹ + η_g) < ε) ∧
    Filter.Tendsto bk.M Filter.atTop (nhds bk.S) ∧
    (∀ (S' : X) (ψ : ℕ → ℕ), StrictMono ψ →
      Filter.Tendsto (bk.M ∘ ψ) Filter.atTop (nhds S') → S' = bk.S) ∧
    (∃ (C_E c₀ : ℝ), 0 < C_E ∧ 0 < c₀ ∧
      (∀ n : ℕ, 1 ≤ n → bk.E n ≤ C_E * (n : ℝ) ^ (-betaExp (pExp oai.θ oai.c))) ∧
      (∀ j : ℕ, 1 ≤ j →
        2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
          delayedRadius eu.Q eu.R_in (stepAmplitude bk.E) j)) ∧
    Filter.Tendsto cm.M Filter.atTop (nhds cm.S) ∧
    (∀ (S' : X) (ψ : ℕ → ℕ), StrictMono ψ →
      Filter.Tendsto (cm.M ∘ ψ) Filter.atTop (nhds S') → S' = cm.S) ∧
    (∀ t' ∈ Set.Icc iso.t₀ iso.t₂,
      iso.ν t' (Metric.ball iso.x₀ ((2 * (iso.R_max + 1) - 1 / 2) * iso.r₁)) = 0) := by
  have hE4 := sec_5_chebyshev_regular_slice_and_prefix_summability_proved
  have hE5 := thm_1_3_delayed_radius_and_polynomial_rates_proved
  have hE8 := lem_7_3_curved_capped_radii_and_curved_rates_proved
  exact sec_2_to_7_end_to_end_mcf_uniqueness_pipeline_of hE4.1
    (fun θ η c Q R_in C hη hηc hcθ hθ hQ hR hC =>
      (hE4.2.2.2.1 θ η c Q R_in C hη hηc hcθ hθ hQ hR hC).choose_spec.choose_spec.2.2.2.2)
    hE5.2.1 hE5.2.2.2.1 hE5.2.2.2.2
    (fun θ η c Q R_in τ_shift C hη hηc hcθ hθ hQ hR hτge hτ hC =>
      (hE8.2.2.1 θ η c Q R_in τ_shift C hη hηc hcθ hθ hQ hR hτge hτ hC).choose_spec.choose_spec.2.2.2.2)
    hE8.2.2.2 whi eh bk oai pc eu iso cm

end MCFAllTimesUniqueness
