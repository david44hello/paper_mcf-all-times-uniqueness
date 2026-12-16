-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions and Typed Conditional Interfaces for `MCFAllTimesUniqueness`

Pure-Mathlib definitions, concrete geometric/measure-theoretic objects, and typed
conditional-implication interfaces accompanying
*Tangent Flows Are Unique at All Singular Times in Surface Mean Curvature Flow*.

## Scope Architecture

- **8 Unconditional Pure-Mathlib Core Engines (`UNCONDITIONAL-CORE`, zero external interfaces):**
  1. `lem_2_1_loc_mono_algebra_and_gaussian_tails` (Section 2.2 Lemma 2.1, Section 5 Lemma 5.1(3), Section 7.1 Lemma 7.1)
  2. `thm_1_1_density_gap_point_picking_and_barriers` (Section 3 Theorem 1.1)
  3. `prop_4_1_diverging_slab_margins_and_junctions` (Section 4 Proposition 4.1, Section 5)
  4. `sec_5_chebyshev_regular_slice_and_prefix_summability` (Section 5 Chebyshev regular slices, delayed radii, prefix summability, and bootstrap closing)
  5. `thm_1_3_delayed_radius_and_polynomial_rates` (Section 6.1--6.2 Theorem 1.3(1)--(2): polynomial energy decay without `log log` loss, tail summability, growing-aperture radius, `C^k` interpolation, and parabolic-cone equivalence)
  6. `thm_1_3_empty_collar_and_brakke_subtraction` (Section 6.3 and Section 7.3 Theorem 1.3(3) / Theorem 1.4(3): compact-shrinker radius bound, fixed empty-collar containment, measure-theoretic Brakke subtraction, and post-extinction emptiness)
  7. `lem_7_2_gluing_radius_shift_and_curved_forcing` (Section 7.2 Lemma 7.2: glued area ratios, `R_j - 3` collar/exponent shifts, capped-radius forcing dominance, and curved Lojasiewicz subadditivity)
  8. `lem_7_3_curved_capped_radii_and_curved_rates` (Section 7.3 Lemma 7.3 and Theorem 1.4(3): capped delayed-radius recurrence, curved metric decay, curved prefix summability, and curved polynomial rates with growing-aperture radius)
- **2 Structural Non-Vacuity Witnesses (`CONSISTENCY-WITNESS`):**
  `nv_individual_mcf_interfaces`, `nv_joint_mcf_interface` constructively witnessing inhabitance
  of every typed interface structure individually and jointly.
- **6 Conditional Main-Theorem & Section-Pipeline Assemblies (`CONDITIONAL-DEDUCTION`, `PROVED GIVEN`):**
  `thm_1_1_curved_weak_pseudolocality`, `prop_4_1_weak_uniform_comparison`,
  `thm_1_2_all_times_uniqueness_R3`, `thm_1_3_rates_isolation_and_axes`,
  `thm_1_4_curved_three_manifold_uniqueness`, `sec_2_to_7_end_to_end_mcf_uniqueness_pipeline`.
-/

@[expose] public section

open scoped Topology ENNReal MeasureTheory

namespace MCFAllTimesUniqueness

/-! ### 1. Euclidean Geometry, Cylinders, Parabolic Cones, and Empty Collars -/

/-- Ambient Euclidean three-space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Horizontal squared distance between two points in `ℝ³ = ℝ² × ℝ`. -/
def horizNormSq (p q : Vec3) : ℝ :=
  (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

/-- Open vertical cylinder `C_r(x)` in `ℝ³ = ℝ² × ℝ` (Section 1.1). -/
def openCylinder (x : Vec3) (r : ℝ) : Set Vec3 :=
  {p | horizNormSq p x < r ^ 2 ∧ |p 2 - x 2| < r}

/-- Backward parabolic cone `C_R^-(x₀, t₀; δ)` (Theorem 1.3(1)). -/
def backwardParabolicCone (x₀ : Vec3) (t₀ R δ : ℝ) : Set (Vec3 × ℝ) :=
  {p | t₀ - δ < p.2 ∧ p.2 < t₀ ∧ ‖p.1 - x₀‖ ≤ R * Real.sqrt (t₀ - p.2)}

/-- Fixed open spherical collar `A` around `x₀` of radii `(2 R_S ± 1/2) r₁` (Section 6.3). -/
def fixedOpenCollar (x₀ : Vec3) (R_S r₁ : ℝ) : Set Vec3 :=
  {x | (2 * R_S - 1 / 2) * r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < (2 * R_S + 1 / 2) * r₁}

/-- Closure of the fixed spherical collar `A` (Section 6.3). -/
def fixedClosedCollar (x₀ : Vec3) (R_S r₁ : ℝ) : Set Vec3 :=
  {x | (2 * R_S - 1 / 2) * r₁ ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ (2 * R_S + 1 / 2) * r₁}

/-- Open empty spherical shell `B_{3 R_S r₁}(x₀) \ cl(B_{R_S r₁}(x₀))` (Section 6.3). -/
def emptySphericalShell (x₀ : Vec3) (R_S r₁ : ℝ) : Set Vec3 :=
  {x | R_S * r₁ < ‖x - x₀‖ ∧ ‖x - x₀‖ < 3 * R_S * r₁}

/-- Quadratic area-ratio bound for a Borel measure `μ` on `ℝ³` centered at `y`. -/
def HasQuadAreaBoundAt (μ : MeasureTheory.Measure Vec3) (y : Vec3) (Λ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → μ (Metric.closedBall y r) ≤ ENNReal.ofReal (Λ * r ^ 2)

/-- Uniform quadratic area-ratio bound on all balls of `ℝ³`. -/
def HasGlobalQuadAreaBound (μ : MeasureTheory.Measure Vec3) (Λ : ℝ) : Prop :=
  ∀ y : Vec3, HasQuadAreaBoundAt μ y Λ

/-! ### 2. Delayed Radii, Capped Curved Radii, and Lojasiewicz Exponents -/

/-- Step energy increment `a_j = √(E(j) - E(j+1))` (Section 5). -/
noncomputable def stepAmplitude (E : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (E j - E (j + 1))

/-- Raw slice radius `r_j = √(8 log(1 / a_j))` when `a_j > 0` (Section 5). -/
noncomputable def rawSliceRadius (a : ℝ) : ℝ :=
  Real.sqrt (8 * Real.log (1 / a))

/-- Flat delayed radius sequence `R_j = min{Q^j R_in, min_{0 ≤ i ≤ j} Q^{j-i} r_i}` (Section 5).
When `a_j = 0`, `r_j = +∞` does not constrain the minimum. -/
noncomputable def delayedRadius (Q R_in : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => if 0 < a 0 then min R_in (rawSliceRadius (a 0)) else R_in
  | j + 1 =>
    let prev := Q * delayedRadius Q R_in a j
    if 0 < a (j + 1) then min prev (rawSliceRadius (a (j + 1))) else prev

/-- Curved radius cap `R_max(j) = √(4 (τ_shift + j))` (Lemma 7.3). -/
noncomputable def curvedMaxRadius (τ_shift : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (4 * (τ_shift + (j : ℝ)))

/-- Capped delayed radius sequence for curved three-manifolds (Lemma 7.3). -/
noncomputable def cappedDelayedRadius (Q R_in τ_shift : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 =>
    let base := min R_in (curvedMaxRadius τ_shift 0)
    if 0 < a 0 then min base (rawSliceRadius (a 0)) else base
  | j + 1 =>
    let prev := min (Q * cappedDelayedRadius Q R_in τ_shift a j) (curvedMaxRadius τ_shift (j + 1))
    if 0 < a (j + 1) then min prev (rawSliceRadius (a (j + 1))) else prev

/-- Lojasiewicz rate exponent `p = (θ - c) / (1 - c)` (Section 5). -/
noncomputable def pExp (θ c : ℝ) : ℝ := (θ - c) / (1 - c)

/-- Contraction exponent `κ = (1 - η) / (1 - c) > 1` (Section 5). -/
noncomputable def kappaExp (η c : ℝ) : ℝ := (1 - η) / (1 - c)

/-- Squared radius factor `q = Q² > 1` (Section 5). -/
noncomputable def qExp (Q : ℝ) : ℝ := Q ^ 2

/-- Gaussian decay exponent `h = κ / 8` (Section 5). -/
noncomputable def hExp (η c : ℝ) : ℝ := kappaExp η c / 8

/-- Geometric tail constant `B(R) = e^{-h R²} / (1 - e^{-h(q-1)R²})` (Section 5). -/
noncomputable def BConst (η c Q R : ℝ) : ℝ :=
  Real.exp (-hExp η c * R ^ 2) / (1 - Real.exp (-hExp η c * (qExp Q - 1) * R ^ 2))

/-- Dyadic decay exponent `α = 2 (1 - p)` (Section 6.2). -/
noncomputable def alphaExp (p : ℝ) : ℝ := 2 * (1 - p)

/-- Energy polynomial rate exponent `β = 1 / (1 - 2p)` (Section 6.2). -/
noncomputable def betaExp (p : ℝ) : ℝ := 1 / (1 - 2 * p)

/-- Observation / tail length polynomial rate exponent `γ_rate = p / (1 - 2p)` (Section 6.2). -/
noncomputable def gammaRateExp (p : ℝ) : ℝ := p / (1 - 2 * p)

/-- Curved forcing exponent `β₀ = (1 - θ) / (1 - c)` (Lemma 7.3(3)). -/
noncomputable def beta0Exp (θ c : ℝ) : ℝ := (1 - θ) / (1 - c)

/-- Curved combined decay exponent `σ = min{β₀, 4 h}` (Lemma 7.3(3)). -/
noncomputable def sigmaExp (θ η c : ℝ) : ℝ := min (beta0Exp θ c) (4 * hExp η c)

/-- Discrete flat Lojasiewicz inequality `E(j+1)^{1-θ} ≤ C (a_j + e^{-(1-η) R_j² / 8})` on `0 ≤ j ≤ n`. -/
def DiscreteLojasiewiczPrefix (E : ℕ → ℝ) (θ η Q R_in C : ℝ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ n →
    (E (j + 1)) ^ (1 - θ) ≤
      C * (stepAmplitude E j +
        Real.exp (-(1 - η) * (delayedRadius Q R_in (stepAmplitude E) j) ^ 2 / 8))

/-- Global discrete flat Lojasiewicz inequality for all `j ≥ 0`. -/
def DiscreteLojasiewiczAll (E : ℕ → ℝ) (θ η Q R_in C : ℝ) : Prop :=
  ∀ j : ℕ,
    (E (j + 1)) ^ (1 - θ) ≤
      C * (stepAmplitude E j +
        Real.exp (-(1 - η) * (delayedRadius Q R_in (stepAmplitude E) j) ^ 2 / 8))

/-- Discrete curved Lojasiewicz inequality with `O(e^{-(1-θ)(τ_shift + j)})` forcing on `0 ≤ j ≤ n`. -/
def CurvedDiscreteLojasiewiczPrefix (E : ℕ → ℝ) (θ η Q R_in τ_shift C : ℝ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ n →
    (E (j + 1)) ^ (1 - θ) ≤
      C * (stepAmplitude E j +
        Real.exp (-(1 - η) * (cappedDelayedRadius Q R_in τ_shift (stepAmplitude E) j) ^ 2 / 8) +
        Real.exp (-(1 - θ) * (τ_shift + (j : ℝ))))

/-- Global discrete curved Lojasiewicz inequality for all `j ≥ 0`. -/
def CurvedDiscreteLojasiewiczAll (E : ℕ → ℝ) (θ η Q R_in τ_shift C : ℝ) : Prop :=
  ∀ j : ℕ,
    (E (j + 1)) ^ (1 - θ) ≤
      C * (stepAmplitude E j +
        Real.exp (-(1 - η) * (cappedDelayedRadius Q R_in τ_shift (stepAmplitude E) j) ^ 2 / 8) +
        Real.exp (-(1 - θ) * (τ_shift + (j : ℝ))))

/-! ### 3. Typed Conditional Interfaces (Cited Prior Theorems & PDE/Geometry Bridges) -/

/-- Cited prior input from White (Ann. of Math. 2005, Thm. 3.1, Props. 2.10 & 3.2(1)):
universal epsilon-regularity threshold and density gap on the spectrum of Euclidean self-shrinker
Gaussian densities. -/
structure WhiteEpsRegInput where
  epsWhite : ℝ
  epsWhite_pos : 0 < epsWhite
  epsWhite_lt_half : epsWhite < 1 / 2
  isShrinkerDensity : ℝ → Prop
  one_is_shrinker : isShrinkerDensity 1
  shrinker_ge_one : ∀ Θ : ℝ, isShrinkerDensity Θ → 1 ≤ Θ
  density_gap : ∀ Θ : ℝ, isShrinkerDensity Θ → Θ < 1 + epsWhite → Θ = 1

/-- Cited prior input from Ecker--Huisken (Invent. Math. 1991, Cor. 3.2(ii), Thm. 3.4, Cor. 3.5(ii))
and parabolic Schauder interior derivative bootstrap for smooth graphical MCF: scale-invariant
order-`m` curvature derivative norm obeying Eq. (1.2). -/
structure EH91InteriorInput where
  curvDerivNorm : ℕ → ℝ → ℝ → ℝ
  curvDerivNorm_nonneg : ∀ m s t, 0 ≤ curvDerivNorm m s t
  graph_deriv_bounds : ∀ (Λ υ ϑ : ℝ) (m : ℕ), 0 < Λ → 0 < υ → υ < 1 / 4 → 0 < ϑ → ϑ < 1 →
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ (s t : ℝ), 0 < s → 0 < t →
      curvDerivNorm m s t ≤ C_m * (s⁻¹ + (Real.sqrt t)⁻¹) ^ (m + 1)

/-- Cited prior input from Bamler--Kleiner (2024, Thms. 1.1, 1.2, 1.7(b), 1.10, Lemmas 2.7, 2.10,
2.13, 2.17) and Wang (2016, Thm. 1.1): bounded almost-regular flows in `ℝ³`, full-measure regular
times, rescaled Huisken monotonicity, quadratic area-ratio bound, and subsequential convergence of
rescaled slices to a smooth multiplicity-one separated-end self-shrinker `S` in a metric space `X`
of local slice geometries. -/
structure BK24AlmostRegularInput (X : Type*) [MetricSpace X] where
  Λ : ℝ
  Λ_pos : 0 < Λ
  Treg : Set ℝ
  Treg_full : ∀ j : ℕ, MeasureTheory.volume (Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) \ Treg) = 0
  E : ℕ → ℝ
  E_nonneg : ∀ j, 0 ≤ E j
  E_antitone : Antitone E
  E_tendsto_zero : Filter.Tendsto E Filter.atTop (nhds 0)
  d : ℝ → ℝ
  d_meas : Measurable d
  d_nonneg : ∀ τ, 0 ≤ d τ
  mono_step : ∀ j : ℕ,
    ∫⁻ τ in Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5), ENNReal.ofReal ((d τ) ^ 2) ≤
      ENNReal.ofReal (E j - E (j + 1))
  M : ℕ → X
  S : X
  φ : ℕ → ℕ
  φ_strictMono : StrictMono φ
  subseq_tendsto : Filter.Tendsto (M ∘ φ) Filter.atTop (nhds S)

/-- Cited prior input from OpenAI (2026, §§3--8, Prop. 8.1, Lemma 9.1, Lemma 2.1):
static Lojasiewicz--Simon exponents `(θ, γ, η, c)`, weak graph tolerance, and all-endpoint
Brakke upgrade from almost-everywhere agreement on `(-∞, 0)` to every negative time `s < 0`. -/
structure OAI26StaticInput where
  θ : ℝ
  θ_pos : 0 < θ
  θ_lt_half : θ < 1 / 2
  γ : ℝ
  γ_pos : 0 < γ
  η : ℝ
  c : ℝ
  η_pos : 0 < η
  η_lt_c : η < c
  c_lt_θ : c < θ
  C_LS : ℝ
  C_LS_pos : 0 < C_LS
  epsWeak : ℝ
  epsWeak_pos : 0 < epsWeak
  isBrakkeTangent : (ℝ → MeasureTheory.Measure Vec3) → Prop
  all_endpoint_upgrade : ∀ ν ν₀ : ℝ → MeasureTheory.Measure Vec3,
    isBrakkeTangent ν → isBrakkeTangent ν₀ →
    (∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Iio (0 : ℝ)), ν s = ν₀ s) →
    ∀ s : ℝ, s < 0 → ν s = ν₀ s

/-- Paper geometric-analysis parameters and vanishing comparison modulus for curved weak-flow
graphical pseudolocality (Theorem 1.1) and multi-slab uniform comparison (Proposition 4.1). -/
structure CurvedPseudolocAndComparisonBridge where
  Λ : ℝ
  Λ_pos : 0 < Λ
  υ : ℝ
  υ_pos : 0 < υ
  υ_lt_quarter : υ < 1 / 4
  U : ℝ
  U_pos : 0 < U
  U_lt_one : U < 1
  μ : ℝ
  μ_pos : 0 < μ
  μ_lt_one : μ < 1
  hSlab : ℝ
  hSlab_pos : 0 < hSlab
  A0 : ℝ
  A0_pos : 0 < A0
  comparisonModulus : ℝ → ℝ
  comparisonModulus_nonneg : ∀ x, 0 ≤ comparisonModulus x
  comparisonModulus_tendsto_zero : Filter.Tendsto comparisonModulus (nhds 0) (nhds 0)

/-- Paper flow-level bridge connecting the static single-slice Lojasiewicz input and multi-slab
comparison to the discrete rescaled energy inequality, metric displacement velocity bound,
and Gagliardo--Nirenberg `C^k(K_obs)` interpolation for a bounded almost-regular flow in `ℝ³`. -/
structure EuclideanUniquenessBridge (X : Type*) [MetricSpace X] [CompleteSpace X]
    (bk : BK24AlmostRegularInput X) (oai : OAI26StaticInput) where
  Q : ℝ
  Q_gt_one : 1 < Q
  ζ : ℝ
  ζ_pos : 0 < ζ
  ζ_lt_tenth : ζ < 1 / 10
  Q_lt_prop : Q < (1 - 2 * ζ) * Real.exp (2 / 5)
  R_in : ℝ
  R_in_pos : 0 < R_in
  E0_small : bk.E 0 < 1
  discrete_ls : DiscreteLojasiewiczAll bk.E oai.θ oai.η Q R_in oai.C_LS
  C_v : ℝ
  C_v_pos : 0 < C_v
  step_dist_bound : ∀ j : ℕ, dist (bk.M j) (bk.M (j + 1)) ≤ C_v * stepAmplitude bk.E j
  ckNorm : ℕ → ℕ → ℝ
  ck_nonneg : ∀ k m, 0 ≤ ckNorm k m
  gagliardo_nirenberg : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ C_gn : ℝ, 0 < C_gn ∧ ∃ θ_gn : ℝ, 0 < θ_gn ∧ θ_gn < 1 ∧
      θ_gn * gammaRateExp (pExp oai.θ oai.c) ≤ ε ∧
      ∀ m : ℕ, 1 ≤ m → ckNorm k m ≤ C_gn * (dist (bk.M m) bk.S) ^ (1 - θ_gn)

/-- Paper bridge for fixed empty-collar compact-shrinker isolation (Theorem 1.3(3) & 1.4(3)):
measure-theoretic Brakke inequality on `B_{ρ₀}(x₀)` with exact classical Brakke equality on the
compact component `Σ_t`, plus post-extinction upper area decay. -/
structure CompactShrinkerIsolationBridge where
  x₀ : Vec3
  t₀ : ℝ
  R_max : ℝ
  R_max_eq : 0 ≥ 2 - R_max ^ 2 / 2
  R_max_nonneg : 0 ≤ R_max
  r₁ : ℝ
  r₁_pos : 0 < r₁
  t₂ : ℝ
  t₂_ge_t0 : t₀ ≤ t₂
  t₂_le_bound : t₂ ≤ t₀ + (1 / 10) * r₁ ^ 2
  ν : ℝ → MeasureTheory.Measure Vec3
  muSigma : ℝ → MeasureTheory.Measure Vec3
  M_S : ℝ
  M_S_nonneg : 0 ≤ M_S
  Dν : ℝ → ℝ
  DSigma : ℝ → ℝ
  muSigma_le_ν : ∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀, muSigma t ≤ ν t
  ν_finite : ∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀,
    ν t (Metric.ball x₀ ((2 * (R_max + 1) - 1 / 2) * r₁)) ≠ ⊤
  init_eq : ν (t₀ - r₁ ^ 2) (Metric.ball x₀ ((2 * (R_max + 1) - 1 / 2) * r₁)) =
    muSigma (t₀ - r₁ ^ 2) (Metric.ball x₀ ((2 * (R_max + 1) - 1 / 2) * r₁))
  diss_ge : ∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀, DSigma t ≤ Dν t
  brakke_ineq : ∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀,
    (ν t (Metric.ball x₀ ((2 * (R_max + 1) - 1 / 2) * r₁))).toReal -
      (ν (t₀ - r₁ ^ 2) (Metric.ball x₀ ((2 * (R_max + 1) - 1 / 2) * r₁))).toReal ≤ -Dν t
  classical_eq : ∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀,
    (muSigma t (Metric.ball x₀ ((2 * (R_max + 1) - 1 / 2) * r₁))).toReal -
      (muSigma (t₀ - r₁ ^ 2) (Metric.ball x₀ ((2 * (R_max + 1) - 1 / 2) * r₁))).toReal = -DSigma t
  post_mono : ∀ t' ∈ Set.Icc t₀ t₂, ∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀,
    ν t' (Metric.ball x₀ ((2 * (R_max + 1) - 1 / 2) * r₁)) ≤
      ν t (Metric.ball x₀ ((2 * (R_max + 1) - 1 / 2) * r₁))
  pre_area_decay : ∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀,
    muSigma t (Metric.ball x₀ ((2 * (R_max + 1) - 1 / 2) * r₁)) ≤
      ENNReal.ofReal ((t₀ - t) * M_S)

/-- Paper bridge for curved Riemannian three-manifolds `(N³, g)` (Theorem 1.4, Lemmas 7.1--7.3):
localized curved monotonicity, smooth tail gluing at `R_j - 3/2`, capped delayed-radius discrete
Lojasiewicz inequality with `O(e^{-(1-θ)(τ_shift + j)})` curvature forcing, subsequential tangent
convergence in geodesic normal coordinates, and curved step displacement bound. -/
structure CurvedThreeManifoldBridge (X : Type*) [MetricSpace X] [CompleteSpace X]
    (oai : OAI26StaticInput) where
  Λ : ℝ
  Λ_pos : 0 < Λ
  Λ_S : ℝ
  Λ_S_pos : 0 < Λ_S
  C₀ : ℝ
  C₀_pos : 0 < C₀
  Q : ℝ
  Q_gt_one : 1 < Q
  R_in : ℝ
  R_in_ge_20 : 20 ≤ R_in
  τ_shift : ℝ
  τ_shift_ge : 1 / (Q ^ 2 - 1) ≤ τ_shift
  τ_shift_pos : 0 < τ_shift
  E_tilde : ℕ → ℝ
  E_tilde_nonneg : ∀ j, 0 ≤ E_tilde j
  E_tilde_antitone : Antitone E_tilde
  E_tilde_tendsto_zero : Filter.Tendsto E_tilde Filter.atTop (nhds 0)
  E_tilde0_small : E_tilde 0 < 1
  curved_discrete_ls : CurvedDiscreteLojasiewiczAll E_tilde oai.θ oai.η Q R_in τ_shift oai.C_LS
  M : ℕ → X
  S : X
  φ : ℕ → ℕ
  φ_strictMono : StrictMono φ
  subseq_tendsto : Filter.Tendsto (M ∘ φ) Filter.atTop (nhds S)
  C_v : ℝ
  C_v_pos : 0 < C_v
  curved_step_dist_bound : ∀ j : ℕ,
    dist (M j) (M (j + 1)) ≤ C_v * (stepAmplitude E_tilde j + Real.exp (-(τ_shift + (j : ℝ))))

end MCFAllTimesUniqueness
