-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Defs.Core
public import MCFAllTimesUniqueness.Proofs.PseudolocBarriers
public import MCFAllTimesUniqueness.Proofs.SlabComparison
public import MCFAllTimesUniqueness.Proofs.EmptyCollarBrakke
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proof of Targets 11--16: Conditional Main-Theorem and Pipeline Assemblies

Hypothesis-parameterized assemblies of Theorems 1.1--1.4, Proposition 4.1, and the end-to-end
Sections 2--7 pipeline, combining the proved pure-Mathlib core engines with complete-metric-space
Cauchy convergence, subsequential limit uniqueness, and overlapping-lag curvature bounds.
-/

public section

open scoped Topology ENNReal MeasureTheory

namespace MCFAllTimesUniqueness

/-! ### Complete-Metric-Space Summable-Step Convergence & Tail Distance Bound -/

private lemma dist_le_sum_steps {X : Type*} [MetricSpace X]
    (M : ℕ → X) (a : ℕ → ℝ) (hstep : ∀ j, dist (M j) (M (j + 1)) ≤ a j)
    (m k : ℕ) :
    dist (M m) (M (m + k)) ≤ ∑ j ∈ Finset.range k, a (m + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have htri : dist (M m) (M (m + (k + 1))) ≤
        dist (M m) (M (m + k)) + dist (M (m + k)) (M (m + k + 1)) := by
      simpa [Nat.add_assoc] using dist_triangle (M m) (M (m + k)) (M (m + k + 1))
    linarith [hstep (m + k)]

private lemma tendsto_and_unique_of_summable_steps {X : Type*} [MetricSpace X] [CompleteSpace X]
    (M : ℕ → X) (S : X) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hsub : Filter.Tendsto (M ∘ φ) Filter.atTop (nhds S))
    (a : ℕ → ℝ) (ha_nn : ∀ j, 0 ≤ a j) (hsum : Summable a)
    (hstep : ∀ j, dist (M j) (M (j + 1)) ≤ a j) :
    Filter.Tendsto M Filter.atTop (nhds S) ∧
    (∀ (S' : X) (ψ : ℕ → ℕ), StrictMono ψ →
      Filter.Tendsto (M ∘ ψ) Filter.atTop (nhds S') → S' = S) ∧
    (∀ m : ℕ, dist (M m) S ≤ ∑' j : ℕ, a (m + j)) := by
  have hcauchy : CauchySeq M := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail : Filter.Tendsto (fun N => ∑' j : ℕ, a (N + j)) Filter.atTop (nhds 0) := by
      have h1 := hsum.hasSum.tendsto_sum_nat
      have heq : ∀ N : ℕ, ∑' j : ℕ, a (N + j) = (∑' j : ℕ, a j) - ∑ j ∈ Finset.range N, a j := by
        intro N
        have hsplit := hsum.sum_add_tsum_nat_add N
        have hcomm : (∑' j : ℕ, a (N + j)) = ∑' j : ℕ, a (j + N) := by
          congr 1; ext j; rw [Nat.add_comm]
        linarith
      simp_rw [heq]
      have hsublim : Filter.Tendsto (fun N => (∑' j : ℕ, a j) - ∑ j ∈ Finset.range N, a j)
          Filter.atTop (nhds ((∑' j : ℕ, a j) - ∑' j : ℕ, a j)) :=
        tendsto_const_nhds.sub h1
      simpa using hsublim
    rw [Metric.tendsto_atTop] at htail
    rcases htail ε hε with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro m hm n hn
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have h1 := dist_le_sum_steps M a hstep m k
    have hsum_m : Summable (fun j : ℕ => a (m + j)) := hsum.comp_injective (add_right_injective m)
    have h2 : ∑ j ∈ Finset.range k, a (m + j) ≤ ∑' j : ℕ, a (m + j) :=
      hsum_m.sum_le_tsum (Finset.range k) (fun j _ => ha_nn (m + j))
    have h3 : ∑' j : ℕ, a (m + j) < ε := by
      have h4 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun j => ha_nn (m + j)))] at h4
      exact h4
    linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  have hLsub : Filter.Tendsto (M ∘ φ) Filter.atTop (nhds L) :=
    Filter.Tendsto.comp hL hφ.tendsto_atTop
  have hLS : L = S := tendsto_nhds_unique hLsub hsub
  subst hLS
  refine ⟨hL, ?_, ?_⟩
  · intro S' ψ hψ hψt
    have hLψ : Filter.Tendsto (M ∘ ψ) Filter.atTop (nhds L) :=
      Filter.Tendsto.comp hL hψ.tendsto_atTop
    exact tendsto_nhds_unique hψt hLψ
  · intro m
    have hsum_m : Summable (fun j : ℕ => a (m + j)) := hsum.comp_injective (add_right_injective m)
    have hlim : Filter.Tendsto (fun k : ℕ => dist (M m) (M (m + k))) Filter.atTop (nhds (dist (M m) L)) := by
      have hshift : Filter.Tendsto (fun k : ℕ => M (m + k)) Filter.atTop (nhds L) := by
        have hcomp : Filter.Tendsto (fun k : ℕ => M (k + m)) Filter.atTop (nhds L) :=
          Filter.Tendsto.comp hL (Filter.tendsto_add_atTop_nat m)
        simpa [Nat.add_comm] using hcomp
      exact tendsto_const_nhds.dist hshift
    have hle : ∀ k : ℕ, dist (M m) (M (m + k)) ≤ ∑' j : ℕ, a (m + j) := fun k =>
      le_trans (dist_le_sum_steps M a hstep m k)
        (hsum_m.sum_le_tsum (Finset.range k) (fun j _ => ha_nn (m + j)))
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hle)

/-! ### Conditional Assemblies -/

/-- Proved Target 11: Theorem 1.1 and Lemma 2.1 conditional assembly. -/
theorem thm_1_1_curved_weak_pseudolocality_proved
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
        eh.curvDerivNorm m s t ≤ C_m * (s⁻¹ + (Real.sqrt t)⁻¹) ^ (m + 1)) := by
  have hE2 := thm_1_1_density_gap_point_picking_and_barriers_proved
  refine ⟨?_, ?_, ?_⟩
  · intro k Θ hk hS hprod
    exact hE2.1 whi.isShrinkerDensity k Θ whi.epsWhite hk whi.epsWhite_pos whi.epsWhite_lt_half
      hS (whi.shrinker_ge_one Θ hS) hprod whi.density_gap
  · exact hE2.2.2.2.2 pc.υ pc.υ_pos pc.υ_lt_quarter
  · intro m ϑ hϑ hϑ1
    exact eh.graph_deriv_bounds pc.Λ pc.υ ϑ m pc.Λ_pos pc.υ_pos pc.υ_lt_quarter hϑ hϑ1

/-- Proved Target 12: Proposition 4.1 weak-flow uniform finite comparison assembly. -/
theorem prop_4_1_weak_uniform_comparison_proved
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
        pc.comparisonModulus (ε₀ + lam + R⁻¹ + η_g) < ε) := by
  have hE2 := thm_1_1_density_gap_point_picking_and_barriers_proved
  have hE3 := prop_4_1_diverging_slab_margins_and_junctions_proved.1
    pc.U pc.μ pc.hSlab pc.A0 pc.U_pos pc.U_lt_one pc.μ_pos pc.μ_lt_one pc.hSlab_pos pc.A0_pos
  dsimp only at hE3 ⊢
  refine ⟨hE3.1, ?_, hE3.2.2.1, ?_, ?_, ?_⟩
  · intro R hR
    have h := hE3.2.1 R hR
    exact ⟨h.1, lt_trans h.2.2 h.2.1⟩
  · intro m ϑ tStar hϑ hϑ1 htStar htStarU
    rcases eh.graph_deriv_bounds pc.Λ pc.υ ϑ m pc.Λ_pos pc.υ_pos pc.υ_lt_quarter hϑ hϑ1 with
      ⟨C_m, hCm, hbound⟩
    refine ⟨C_m, hCm, ?_⟩
    intro s t hs ht
    have hlag := hE3.2.2.2 tStar htStar htStarU t ht
    have hmin_pos : 0 < min tStar (pc.hSlab / 2) := lt_min htStar (by linarith [pc.hSlab_pos])
    have hdt_pos : 0 < t - max 0 (t - pc.hSlab / 2) := lt_of_lt_of_le hmin_pos hlag.1
    refine ⟨hlag.1, hlag.2.1, ?_⟩
    have hstep := hbound s (t - max 0 (t - pc.hSlab / 2)) hs hdt_pos
    have hsqrt_le : Real.sqrt (min tStar (pc.hSlab / 2)) ≤ Real.sqrt (t - max 0 (t - pc.hSlab / 2)) :=
      Real.sqrt_le_sqrt hlag.1
    have hinv_le : (Real.sqrt (t - max 0 (t - pc.hSlab / 2)))⁻¹ ≤
        (Real.sqrt (min tStar (pc.hSlab / 2)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hmin_pos) hsqrt_le
    have hpow_le : (s⁻¹ + (Real.sqrt (t - max 0 (t - pc.hSlab / 2)))⁻¹) ^ (m + 1) ≤
        (s⁻¹ + (Real.sqrt (min tStar (pc.hSlab / 2)))⁻¹) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (m + 1)
    exact le_trans hstep (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCm))
  · intro k Θ hk hS hprod
    exact hE2.1 whi.isShrinkerDensity k Θ whi.epsWhite hk whi.epsWhite_pos whi.epsWhite_lt_half
      hS (whi.shrinker_ge_one Θ hS) hprod whi.density_gap
  · intro ε hε
    have htend := Metric.tendsto_nhds_nhds.mp pc.comparisonModulus_tendsto_zero ε hε
    rcases htend with ⟨δ, hδ, hmap⟩
    refine ⟨δ, hδ, ?_⟩
    intro ε₀ lam R η_g hε₀ hlam hR hηg hsum
    have harg_nn : 0 ≤ ε₀ + lam + R⁻¹ + η_g := by positivity
    have hdist : dist (ε₀ + lam + R⁻¹ + η_g) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg harg_nn]
      exact hsum
    have hres := hmap hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pc.comparisonModulus_nonneg _)] at hres
    exact hres

/-- Proved Target 13 (parameterized on Engine 4): Theorem 1.2 all-times uniqueness in `ℝ³`. -/
theorem thm_1_2_all_times_uniqueness_R3_of
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hCheb : ∀ (Treg : Set ℝ) (d : ℝ → ℝ) (j : ℕ) (a : ℝ),
      0 ≤ a → Measurable d → (∀ τ, 0 ≤ d τ) →
      MeasureTheory.volume (Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) \ Treg) = 0 →
      (∫⁻ τ in Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5), ENNReal.ofReal ((d τ) ^ 2) ≤
        ENNReal.ofReal (a ^ 2)) →
      ∃ τ ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) ∩ Treg,
        d τ ≤ Real.sqrt 5 * a ∧ (a = 0 → d τ = 0))
    (hSum : ∀ (θ η c Q R_in C : ℝ),
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      ∀ E : ℕ → ℝ, (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
      Filter.Tendsto E Filter.atTop (nhds 0) →
      DiscreteLojasiewiczAll E θ η Q R_in C →
      Summable (stepAmplitude E))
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
  have hsumE : Summable (stepAmplitude bk.E) :=
    hSum oai.θ oai.η oai.c eu.Q eu.R_in oai.C_LS oai.η_pos oai.η_lt_c oai.c_lt_θ oai.θ_lt_half
      eu.Q_gt_one eu.R_in_pos oai.C_LS_pos bk.E bk.E_nonneg bk.E_antitone eu.E0_small
      bk.E_tendsto_zero eu.discrete_ls
  have hsum_step : Summable (fun j => eu.C_v * stepAmplitude bk.E j) := hsumE.mul_left eu.C_v
  have hconv := tendsto_and_unique_of_summable_steps bk.M bk.S bk.φ bk.φ_strictMono
    bk.subseq_tendsto (fun j => eu.C_v * stepAmplitude bk.E j)
    (fun j => mul_nonneg (le_of_lt eu.C_v_pos) (Real.sqrt_nonneg _)) hsum_step eu.step_dist_bound
  refine ⟨?_, hsumE, hconv.1, hconv.2.1, ?_⟩
  · intro j
    have hdiff_nn : 0 ≤ bk.E j - bk.E (j + 1) := sub_nonneg.mpr (bk.E_antitone (Nat.le_succ j))
    have hsq : (stepAmplitude bk.E j) ^ 2 = bk.E j - bk.E (j + 1) := Real.sq_sqrt hdiff_nn
    rcases hCheb bk.Treg bk.d j (stepAmplitude bk.E j) (Real.sqrt_nonneg _) bk.d_meas bk.d_nonneg
        (bk.Treg_full j) (by rw [hsq]; exact bk.mono_step j) with ⟨τ, hτmem, hτle, _⟩
    exact ⟨τ, hτmem, hτle⟩
  · intro ν₁ ν₂ ν_S h1 h2 hS hae1 hae2 s hs
    have eq1 := oai.all_endpoint_upgrade ν₁ ν_S h1 hS hae1 s hs
    have eq2 := oai.all_endpoint_upgrade ν₂ ν_S h2 hS hae2 s hs
    exact eq1.trans eq2.symm

/-- Proved Target 14 (parameterized on Engines 4 & 5): Theorem 1.3(1)--(4) rates, cone embedding,
growing-aperture radius, two-sided compact-shrinker isolation, and unique asymptotic invariants. -/
theorem thm_1_3_rates_isolation_and_axes_of
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hSum : ∀ (θ η c Q R_in C : ℝ),
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      ∀ E : ℕ → ℝ, (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
      Filter.Tendsto E Filter.atTop (nhds 0) →
      DiscreteLojasiewiczAll E θ η Q R_in C →
      Summable (stepAmplitude E))
    (hRates : ∀ (E : ℕ → ℝ) (θ η c Q R_in C : ℝ),
      (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 → Filter.Tendsto E Filter.atTop (nhds 0) →
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      DiscreteLojasiewiczAll E θ η Q R_in C →
      ∃ (C_E K c₀ : ℝ), 0 < C_E ∧ 0 < K ∧ 0 < c₀ ∧
        (∀ n : ℕ, 1 ≤ n → E n ≤ C_E * (n : ℝ) ^ (-betaExp (pExp θ c))) ∧
        (∀ m : ℕ, 1 ≤ m →
          ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-gammaRateExp (pExp θ c))) ∧
        (∀ j : ℕ, 1 ≤ j →
          2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
            delayedRadius Q R_in (stepAmplitude E) j))
    (hGN : ∀ (v ck : ℝ → ℝ) (C₀ C_gn γ θ_gn ε : ℝ),
      0 < C₀ → 0 < C_gn → 0 < γ → 0 < θ_gn → θ_gn < 1 → θ_gn * γ ≤ ε →
      (∀ τ, 1 ≤ τ → 0 ≤ v τ) →
      (∀ τ, 1 ≤ τ → v τ ≤ C₀ * τ ^ (-γ)) →
      (∀ τ, 1 ≤ τ → ck τ ≤ C_gn * (v τ) ^ (1 - θ_gn)) →
      ∀ τ, 1 ≤ τ → ck τ ≤ (C_gn * C₀ ^ (1 - θ_gn)) * τ ^ (-γ + ε))
    (hCone : ∀ (x₀ : Vec3) (t₀ R τStar c₀ : ℝ), 0 < R → 0 < c₀ →
      (∀ p ∈ backwardParabolicCone x₀ t₀ R (Real.exp (-τStar)),
        τStar < -Real.log (t₀ - p.2) ∧
        ‖Real.exp ((-Real.log (t₀ - p.2)) / 2) • (p.1 - x₀)‖ ≤ R) ∧
      ∃ τ₁ : ℝ, 1 < τ₁ ∧ ∀ τ : ℝ, τ₁ ≤ τ → 2 * R ≤ c₀ * Real.sqrt (Real.log τ))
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
  dsimp only
  have hsumE : Summable (stepAmplitude bk.E) :=
    hSum oai.θ oai.η oai.c eu.Q eu.R_in oai.C_LS oai.η_pos oai.η_lt_c oai.c_lt_θ oai.θ_lt_half
      eu.Q_gt_one eu.R_in_pos oai.C_LS_pos bk.E bk.E_nonneg bk.E_antitone eu.E0_small
      bk.E_tendsto_zero eu.discrete_ls
  have hconv := tendsto_and_unique_of_summable_steps bk.M bk.S bk.φ bk.φ_strictMono
    bk.subseq_tendsto (fun j => eu.C_v * stepAmplitude bk.E j)
    (fun j => mul_nonneg (le_of_lt eu.C_v_pos) (Real.sqrt_nonneg _))
    (hsumE.mul_left eu.C_v) eu.step_dist_bound
  rcases hRates bk.E oai.θ oai.η oai.c eu.Q eu.R_in oai.C_LS bk.E_nonneg bk.E_antitone
      eu.E0_small bk.E_tendsto_zero oai.η_pos oai.η_lt_c oai.c_lt_θ oai.θ_lt_half eu.Q_gt_one
      eu.R_in_pos oai.C_LS_pos eu.discrete_ls with ⟨C_E, K, c₀, hCE, hK, hc₀, hEn, hTail, hRad⟩
  have hdist_rate : ∀ m : ℕ, 1 ≤ m →
      dist (bk.M m) bk.S ≤ (eu.C_v * K) * (m : ℝ) ^ (-gammaRateExp (pExp oai.θ oai.c)) := by
    intro m hm
    have h1 := hconv.2.2 m
    rw [tsum_mul_left] at h1
    calc dist (bk.M m) bk.S
        ≤ eu.C_v * ∑' j : ℕ, stepAmplitude bk.E (m + j) := h1
      _ ≤ eu.C_v * (K * (m : ℝ) ^ (-gammaRateExp (pExp oai.θ oai.c))) :=
          mul_le_mul_of_nonneg_left (hTail m hm) (le_of_lt eu.C_v_pos)
      _ = (eu.C_v * K) * (m : ℝ) ^ (-gammaRateExp (pExp oai.θ oai.c)) := by ring
  have hγ_pos : 0 < gammaRateExp (pExp oai.θ oai.c) := by
    unfold gammaRateExp pExp
    have h1c : 0 < 1 - oai.c := by linarith [oai.c_lt_θ, oai.θ_lt_half]
    have hp_pos : 0 < (oai.θ - oai.c) / (1 - oai.c) := div_pos (by linarith [oai.c_lt_θ]) h1c
    have h12p : 0 < 1 - 2 * ((oai.θ - oai.c) / (1 - oai.c)) := by
      have hnum : 0 < (1 - oai.c) - 2 * (oai.θ - oai.c) := by linarith [oai.θ_lt_half, oai.η_pos, oai.η_lt_c]
      have : 1 - 2 * ((oai.θ - oai.c) / (1 - oai.c)) = ((1 - oai.c) - 2 * (oai.θ - oai.c)) / (1 - oai.c) := by
        field_simp
      rw [this]
      exact div_pos hnum h1c
    exact div_pos hp_pos h12p
  have hE6 := thm_1_3_empty_collar_and_brakke_subtraction_proved
  have hR2 := hE6.1 iso.R_max iso.R_max_nonneg iso.R_max_eq
  have hρ₀_pos : 0 < (2 * (iso.R_max + 1) - 1 / 2) * iso.r₁ := by nlinarith [iso.r₁_pos]
  have hiso := hE6.2.2 iso.x₀ iso.t₀ iso.t₂ ((2 * (iso.R_max + 1) - 1 / 2) * iso.r₁) iso.M_S iso.r₁
    iso.ν iso.muSigma iso.Dν iso.DSigma iso.r₁_pos hρ₀_pos iso.t₂_ge_t0 iso.M_S_nonneg
    iso.muSigma_le_ν iso.ν_finite iso.init_eq iso.diss_ge iso.brakke_ineq iso.classical_eq
    iso.post_mono iso.pre_area_decay
  refine ⟨⟨C_E, K, eu.C_v * K, c₀, hCE, hK, mul_pos eu.C_v_pos hK, hc₀,
      fun x₀ t₀ R τStar hR => hCone x₀ t₀ R τStar c₀ hR hc₀,
      hEn, hTail, hdist_rate, hRad, ?_⟩, ⟨hR2.1, hR2.2, hiso.1, hiso.2⟩, ?_⟩
  · intro k ε hε
    rcases eu.gagliardo_nirenberg k ε hε with ⟨C_gn, hCgn, θ_gn, hθgn0, hθgn1, hθγ, hgn⟩
    refine ⟨C_gn * (eu.C_v * K) ^ (1 - θ_gn), mul_pos hCgn (Real.rpow_pos_of_pos (mul_pos eu.C_v_pos hK) _), ?_⟩
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 := hGN
      (fun τ => if h : 1 ≤ τ ∧ τ = (m : ℝ) then dist (bk.M m) bk.S else 0)
      (fun τ => if h : 1 ≤ τ ∧ τ = (m : ℝ) then eu.ckNorm k m else 0)
      (eu.C_v * K) C_gn (gammaRateExp (pExp oai.θ oai.c)) θ_gn ε
      (mul_pos eu.C_v_pos hK) hCgn hγ_pos hθgn0 hθgn1 hθγ
      (by intro τ _; split_ifs <;> simp [dist_nonneg])
      (by
        intro τ hτ
        split_ifs with h
        · rw [h.2]; exact hdist_rate m hm
        · exact mul_nonneg (le_of_lt (mul_pos eu.C_v_pos hK)) (Real.rpow_nonneg (by linarith) _))
      (by
        intro τ hτ
        split_ifs with h
        · exact hgn m hm
        · exact mul_nonneg (le_of_lt hCgn) (Real.rpow_nonneg (le_refl 0) _))
      (m : ℝ) hm1
    simpa [hm1] using h1
  · intro α inv S' ψ hψ hψt
    exact congrArg inv (hconv.2.1 S' ψ hψ hψt)

/-- Proved Target 15 (parameterized on Engine 8): Theorem 1.4 curved three-manifold uniqueness,
rates, growing-aperture radius, two-sided compact-shrinker isolation, unique invariants, and
pairwise all-endpoint Brakke uniqueness. -/
theorem thm_1_4_curved_three_manifold_uniqueness_of
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hCurvedSum : ∀ (θ η c Q R_in τ_shift C : ℝ),
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in →
      1 / (Q ^ 2 - 1) ≤ τ_shift → 0 < τ_shift → 0 < C →
      ∀ E : ℕ → ℝ, (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
      Filter.Tendsto E Filter.atTop (nhds 0) →
      CurvedDiscreteLojasiewiczAll E θ η Q R_in τ_shift C →
      Summable (stepAmplitude E))
    (hCurvedRates : ∀ (E : ℕ → ℝ) (θ η c Q R_in τ_shift C : ℝ),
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
            cappedDelayedRadius Q R_in τ_shift (stepAmplitude E) j))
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
  dsimp only
  have hRin_pos : 0 < cm.R_in := by linarith [cm.R_in_ge_20]
  have hsumE : Summable (stepAmplitude cm.E_tilde) :=
    hCurvedSum oai.θ oai.η oai.c cm.Q cm.R_in cm.τ_shift oai.C_LS
      oai.η_pos oai.η_lt_c oai.c_lt_θ oai.θ_lt_half cm.Q_gt_one hRin_pos cm.τ_shift_ge
      cm.τ_shift_pos oai.C_LS_pos cm.E_tilde cm.E_tilde_nonneg cm.E_tilde_antitone
      cm.E_tilde0_small cm.E_tilde_tendsto_zero cm.curved_discrete_ls
  have hsum_exp : Summable (fun j : ℕ => Real.exp (-(cm.τ_shift + (j : ℝ)))) := by
    have heq : (fun j : ℕ => Real.exp (-(cm.τ_shift + (j : ℝ)))) =
        fun j : ℕ => Real.exp (-cm.τ_shift) * (Real.exp (-1)) ^ j := by
      ext j
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [heq]
    have hlt1 : Real.exp (-1 : ℝ) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    exact (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hlt1).mul_left _
  have hsum_step : Summable (fun j : ℕ =>
      cm.C_v * (stepAmplitude cm.E_tilde j + Real.exp (-(cm.τ_shift + (j : ℝ))))) :=
    (hsumE.add hsum_exp).mul_left cm.C_v
  have hconv := tendsto_and_unique_of_summable_steps cm.M cm.S cm.φ cm.φ_strictMono
    cm.subseq_tendsto
    (fun j => cm.C_v * (stepAmplitude cm.E_tilde j + Real.exp (-(cm.τ_shift + (j : ℝ)))))
    (fun j => mul_nonneg (le_of_lt cm.C_v_pos) (add_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.exp_pos _))))
    hsum_step cm.curved_step_dist_bound
  rcases hCurvedRates cm.E_tilde oai.θ oai.η oai.c cm.Q cm.R_in cm.τ_shift oai.C_LS
      cm.E_tilde_nonneg cm.E_tilde_antitone cm.E_tilde0_small cm.E_tilde_tendsto_zero
      oai.η_pos oai.η_lt_c oai.c_lt_θ oai.θ_lt_half cm.Q_gt_one hRin_pos cm.τ_shift_ge
      cm.τ_shift_pos oai.C_LS_pos cm.curved_discrete_ls with ⟨C_E, K, c₀, hCE, hK, hc₀, hEn, hTail, hRad⟩
  set γ : ℝ := gammaRateExp (pExp oai.θ oai.c)
  have hγ_pos : 0 < γ := by
    unfold γ gammaRateExp pExp
    have h1c : 0 < 1 - oai.c := by linarith [oai.c_lt_θ, oai.θ_lt_half]
    have hp_pos : 0 < (oai.θ - oai.c) / (1 - oai.c) := div_pos (by linarith [oai.c_lt_θ]) h1c
    have h12p : 0 < 1 - 2 * ((oai.θ - oai.c) / (1 - oai.c)) := by
      have hnum : 0 < (1 - oai.c) - 2 * (oai.θ - oai.c) := by linarith [oai.θ_lt_half, oai.η_pos, oai.η_lt_c]
      have : 1 - 2 * ((oai.θ - oai.c) / (1 - oai.c)) = ((1 - oai.c) - 2 * (oai.θ - oai.c)) / (1 - oai.c) := by
        field_simp
      rw [this]
      exact div_pos hnum h1c
    exact div_pos hp_pos h12p
  have hexp_poly : ∃ C_exp : ℝ, 0 < C_exp ∧ ∀ m : ℕ, 1 ≤ m →
      ∑' j : ℕ, Real.exp (-(cm.τ_shift + ((m + j : ℕ) : ℝ))) ≤ C_exp * (m : ℝ) ^ (-γ) := by
    set q_e : ℝ := Real.exp (-1 : ℝ)
    have hqe_pos : 0 < q_e := Real.exp_pos _
    have hqe_lt1 : q_e < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    set N_g : ℕ := Nat.ceil γ + 1
    have hγ_le_N : γ ≤ (N_g : ℝ) := le_trans (Nat.le_ceil γ) (by exact_mod_cast Nat.le_succ _)
    refine ⟨(Nat.factorial N_g : ℝ) / (1 - q_e), div_pos (by positivity) (by linarith), ?_⟩
    intro m hm
    have heq : (fun j : ℕ => Real.exp (-(cm.τ_shift + ((m + j : ℕ) : ℝ)))) =
        fun j : ℕ => Real.exp (-(cm.τ_shift + (m : ℝ))) * q_e ^ j := by
      ext j
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hqe_pos) hqe_lt1]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp_le : Real.exp (-(cm.τ_shift + (m : ℝ))) ≤ Real.exp (-(m : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [cm.τ_shift_pos])
    have hfact : (m : ℝ) ^ N_g / (Nat.factorial N_g : ℝ) ≤ Real.exp (m : ℝ) :=
      Real.pow_div_factorial_le_exp (m : ℝ) (le_of_lt hm_pos) N_g
    have hpow_le : Real.exp (-(m : ℝ)) ≤ (Nat.factorial N_g : ℝ) * (m : ℝ) ^ (-γ) := by
      have h1 : Real.exp (-(m : ℝ)) ≤ (Nat.factorial N_g : ℝ) / (m : ℝ) ^ N_g := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
        have h2 : (m : ℝ) ^ N_g ≤ Real.exp (m : ℝ) * (Nat.factorial N_g : ℝ) :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial N_g : ℝ))).mp hfact
        linarith
      have h2 : (m : ℝ) ^ γ ≤ (m : ℝ) ^ N_g := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hm_ge1 hγ_le_N
      have h3 : (Nat.factorial N_g : ℝ) / (m : ℝ) ^ N_g ≤ (Nat.factorial N_g : ℝ) * (m : ℝ) ^ (-γ) := by
        rw [Real.rpow_neg (le_of_lt hm_pos), div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos γ) h2
      exact le_trans h1 h3
    have hinv_nn : 0 ≤ (1 - q_e)⁻¹ := inv_nonneg.mpr (by linarith)
    calc Real.exp (-(cm.τ_shift + (m : ℝ))) * (1 - q_e)⁻¹
        ≤ Real.exp (-(m : ℝ)) * (1 - q_e)⁻¹ := mul_le_mul_of_nonneg_right hexp_le hinv_nn
      _ ≤ ((Nat.factorial N_g : ℝ) * (m : ℝ) ^ (-γ)) * (1 - q_e)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow_le hinv_nn
      _ = ((Nat.factorial N_g : ℝ) / (1 - q_e)) * (m : ℝ) ^ (-γ) := by ring
  rcases hexp_poly with ⟨C_exp, hCexp, hExpTail⟩
  have hE6 := thm_1_3_empty_collar_and_brakke_subtraction_proved
  have hR2 := hE6.1 iso.R_max iso.R_max_nonneg iso.R_max_eq
  have hρ₀_pos : 0 < (2 * (iso.R_max + 1) - 1 / 2) * iso.r₁ := by nlinarith [iso.r₁_pos]
  have hiso := hE6.2.2 iso.x₀ iso.t₀ iso.t₂ ((2 * (iso.R_max + 1) - 1 / 2) * iso.r₁) iso.M_S iso.r₁
    iso.ν iso.muSigma iso.Dν iso.DSigma iso.r₁_pos hρ₀_pos iso.t₂_ge_t0 iso.M_S_nonneg
    iso.muSigma_le_ν iso.ν_finite iso.init_eq iso.diss_ge iso.brakke_ineq iso.classical_eq
    iso.post_mono iso.pre_area_decay
  refine ⟨hsumE, hconv.1, hconv.2.1,
    ⟨C_E, K, cm.C_v * (K + C_exp), c₀, hCE, hK, mul_pos cm.C_v_pos (add_pos hK hCexp), hc₀,
      hEn, hTail, ?_, hRad⟩,
    hiso.2, ?_, ?_⟩
  · intro m hm
    have h1 := hconv.2.2 m
    have hsumE_m : Summable (fun j : ℕ => stepAmplitude cm.E_tilde (m + j)) :=
      hsumE.comp_injective (add_right_injective m)
    have hsumExp_m : Summable (fun j : ℕ => Real.exp (-(cm.τ_shift + ((m + j : ℕ) : ℝ)))) :=
      hsum_exp.comp_injective (add_right_injective m)
    rw [tsum_mul_left, hsumE_m.tsum_add hsumExp_m] at h1
    have hadd : (∑' j : ℕ, stepAmplitude cm.E_tilde (m + j)) +
        (∑' j : ℕ, Real.exp (-(cm.τ_shift + ((m + j : ℕ) : ℝ)))) ≤ (K + C_exp) * (m : ℝ) ^ (-γ) := by
      have ha := hTail m hm
      have hb := hExpTail m hm
      linarith
    calc dist (cm.M m) cm.S
        ≤ cm.C_v * ((∑' j : ℕ, stepAmplitude cm.E_tilde (m + j)) +
            (∑' j : ℕ, Real.exp (-(cm.τ_shift + ((m + j : ℕ) : ℝ))))) := h1
      _ ≤ cm.C_v * ((K + C_exp) * (m : ℝ) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left hadd (le_of_lt cm.C_v_pos)
      _ = (cm.C_v * (K + C_exp)) * (m : ℝ) ^ (-γ) := by ring
  · intro α inv S' ψ hψ hψt
    exact congrArg inv (hconv.2.1 S' ψ hψ hψt)
  · intro ν₁ ν₂ ν_S h1 h2 hS hae1 hae2 s hs
    have eq1 := oai.all_endpoint_upgrade ν₁ ν_S h1 hS hae1 s hs
    have eq2 := oai.all_endpoint_upgrade ν₂ ν_S h2 hS hae2 s hs
    exact eq1.trans eq2.symm

/-- Proved Target 16: End-to-end Sections 2--7 integration pipeline. -/
theorem sec_2_to_7_end_to_end_mcf_uniqueness_pipeline_of
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hCheb : ∀ (Treg : Set ℝ) (d : ℝ → ℝ) (j : ℕ) (a : ℝ),
      0 ≤ a → Measurable d → (∀ τ, 0 ≤ d τ) →
      MeasureTheory.volume (Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) \ Treg) = 0 →
      (∫⁻ τ in Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5), ENNReal.ofReal ((d τ) ^ 2) ≤
        ENNReal.ofReal (a ^ 2)) →
      ∃ τ ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) ∩ Treg,
        d τ ≤ Real.sqrt 5 * a ∧ (a = 0 → d τ = 0))
    (hSum : ∀ (θ η c Q R_in C : ℝ),
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      ∀ E : ℕ → ℝ, (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
      Filter.Tendsto E Filter.atTop (nhds 0) →
      DiscreteLojasiewiczAll E θ η Q R_in C →
      Summable (stepAmplitude E))
    (hRates : ∀ (E : ℕ → ℝ) (θ η c Q R_in C : ℝ),
      (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 → Filter.Tendsto E Filter.atTop (nhds 0) →
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      DiscreteLojasiewiczAll E θ η Q R_in C →
      ∃ (C_E K c₀ : ℝ), 0 < C_E ∧ 0 < K ∧ 0 < c₀ ∧
        (∀ n : ℕ, 1 ≤ n → E n ≤ C_E * (n : ℝ) ^ (-betaExp (pExp θ c))) ∧
        (∀ m : ℕ, 1 ≤ m →
          ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-gammaRateExp (pExp θ c))) ∧
        (∀ j : ℕ, 1 ≤ j →
          2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
            delayedRadius Q R_in (stepAmplitude E) j))
    (hGN : ∀ (v ck : ℝ → ℝ) (C₀ C_gn γ θ_gn ε : ℝ),
      0 < C₀ → 0 < C_gn → 0 < γ → 0 < θ_gn → θ_gn < 1 → θ_gn * γ ≤ ε →
      (∀ τ, 1 ≤ τ → 0 ≤ v τ) →
      (∀ τ, 1 ≤ τ → v τ ≤ C₀ * τ ^ (-γ)) →
      (∀ τ, 1 ≤ τ → ck τ ≤ C_gn * (v τ) ^ (1 - θ_gn)) →
      ∀ τ, 1 ≤ τ → ck τ ≤ (C_gn * C₀ ^ (1 - θ_gn)) * τ ^ (-γ + ε))
    (hCone : ∀ (x₀ : Vec3) (t₀ R τStar c₀ : ℝ), 0 < R → 0 < c₀ →
      (∀ p ∈ backwardParabolicCone x₀ t₀ R (Real.exp (-τStar)),
        τStar < -Real.log (t₀ - p.2) ∧
        ‖Real.exp ((-Real.log (t₀ - p.2)) / 2) • (p.1 - x₀)‖ ≤ R) ∧
      ∃ τ₁ : ℝ, 1 < τ₁ ∧ ∀ τ : ℝ, τ₁ ≤ τ → 2 * R ≤ c₀ * Real.sqrt (Real.log τ))
    (hCurvedSum : ∀ (θ η c Q R_in τ_shift C : ℝ),
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in →
      1 / (Q ^ 2 - 1) ≤ τ_shift → 0 < τ_shift → 0 < C →
      ∀ E : ℕ → ℝ, (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
      Filter.Tendsto E Filter.atTop (nhds 0) →
      CurvedDiscreteLojasiewiczAll E θ η Q R_in τ_shift C →
      Summable (stepAmplitude E))
    (hCurvedRates : ∀ (E : ℕ → ℝ) (θ η c Q R_in τ_shift C : ℝ),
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
            cappedDelayedRadius Q R_in τ_shift (stepAmplitude E) j))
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
  have h41 := prop_4_1_weak_uniform_comparison_proved whi eh pc
  have h12 := thm_1_2_all_times_uniqueness_R3_of hCheb hSum bk oai eu
  have h13 := thm_1_3_rates_isolation_and_axes_of.{_, 0} hSum hRates hGN hCone bk oai eu iso
  have h14 := thm_1_4_curved_three_manifold_uniqueness_of.{_, 0} hCurvedSum hCurvedRates oai cm iso
  rcases h13.1 with ⟨C_E, _K, _Cobs, c₀, hCE, _hK, _hCobs, hc₀, _hCone', hEn, _hTail, _hDist, hRad, _hCk⟩
  refine ⟨h41.2.2.2.2.1, ?_, h41.2.2.2.2.2,
    h12.2.2.1, h12.2.2.2.1, ⟨C_E, c₀, hCE, hc₀, hEn, hRad⟩,
    h14.2.1, h14.2.2.1, h14.2.2.2.2.1⟩
  intro m ϑ tStar hϑ hϑ1 htStar htStarU
  rcases h41.2.2.2.1 m ϑ tStar hϑ hϑ1 htStar htStarU with ⟨C_m, hCm, hbd⟩
  exact ⟨C_m, hCm, fun s t hs ht => (hbd s t hs ht).2.2⟩

end MCFAllTimesUniqueness
