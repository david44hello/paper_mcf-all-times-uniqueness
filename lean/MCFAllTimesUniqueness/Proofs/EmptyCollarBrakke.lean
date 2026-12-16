-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Engine 6: Fixed Empty-Collar Geometry and Measure-Theoretic Brakke Subtraction (Thm. 1.3(3) / 1.4(3))
-/

public section

open scoped ENNReal MeasureTheory

namespace MCFAllTimesUniqueness

/-- Proved Engine 6: compact-shrinker radius lower bound `R_max ≥ 2`, fixed empty-collar
containment of `2.4 r₁` shrinking spheres (Euclidean speed-4 & curved speed-5), and exact
measure-theoretic Brakke subtraction yielding pre-extinction subset equality and post-extinction
complete local emptiness. -/
theorem thm_1_3_empty_collar_and_brakke_subtraction_proved :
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
      (∀ t' ∈ Set.Icc t₀ t₂, ν t' (Metric.ball x₀ ρ₀) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R_max hnn hge
    have hsq : 4 ≤ R_max ^ 2 := by linarith
    have h2 : 2 ≤ R_max := by nlinarith
    exact ⟨h2, by linarith⟩
  · intro x₀ R_S r₁ hRS hr₁
    refine ⟨?_, by norm_num, by norm_num⟩
    intro q hq x hx
    have hxq : ‖x - q‖ ≤ (12 / 5 : ℝ) * r₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have htri_up : ‖x - x₀‖ ≤ ‖x - q‖ + ‖q - x₀‖ := by
      have : x - x₀ = (x - q) + (q - x₀) := by abel
      rw [this]
      exact norm_add_le _ _
    have htri_lo : ‖q - x₀‖ ≤ ‖q - x‖ + ‖x - x₀‖ := by
      have : q - x₀ = (q - x) + (x - x₀) := by abel
      rw [this]
      exact norm_add_le _ _
    have hsym : ‖q - x‖ = ‖x - q‖ := norm_sub_rev q x
    constructor
    · nlinarith [hq.1]
    · nlinarith [hq.2]
  · intro x₀ t₀ t₂ ρ₀ M_S r₁ ν muSigma Dν DSigma hr₁ hρ₀ ht₂ hMS
      hle hfin hinit hdiss hbrakke hclass hpost hdecay
    set B : Set Vec3 := Metric.ball x₀ ρ₀
    have hball_eq : ∀ t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀, ν t B = muSigma t B := by
      intro t ht
      have hμ_le_ν : muSigma t B ≤ ν t B := hle t ht B
      have hν_fin : ν t B ≠ ⊤ := hfin t ht
      have hμ_fin : muSigma t B ≠ ⊤ := ne_top_of_le_ne_top hν_fin hμ_le_ν
      have htoReal_le : (ν t B).toReal ≤ (muSigma t B).toReal := by
        have h1 := hbrakke t ht
        have h2 := hclass t ht
        have h3 := hdiss t ht
        rw [hinit] at h1
        linarith
      have hle_back : ν t B ≤ muSigma t B :=
        (ENNReal.toReal_le_toReal hν_fin hμ_fin).mp htoReal_le
      exact le_antisymm hle_back hμ_le_ν
    constructor
    · intro t ht E hEm hEB
      have hν_fin : ν t B ≠ ⊤ := hfin t ht
      have hE_le : muSigma t E ≤ ν t E := hle t ht E
      have hC_le : muSigma t (B \ E) ≤ ν t (B \ E) := hle t ht (B \ E)
      have hν_add : ν t E + ν t (B \ E) = ν t B := by
        rw [← MeasureTheory.measure_union disjoint_sdiff_self_right (MeasurableSet.diff Metric.isOpen_ball.measurableSet hEm),
          Set.union_sdiff_cancel hEB]
      have hμ_add : muSigma t E + muSigma t (B \ E) = muSigma t B := by
        rw [← MeasureTheory.measure_union disjoint_sdiff_self_right (MeasurableSet.diff Metric.isOpen_ball.measurableSet hEm),
          Set.union_sdiff_cancel hEB]
      have hsum_eq : muSigma t E + muSigma t (B \ E) = ν t E + ν t (B \ E) := by
        rw [hμ_add, hν_add, hball_eq t ht]
      have hνE_fin : ν t E ≠ ⊤ := ne_top_of_le_ne_top hν_fin (MeasureTheory.measure_mono hEB)
      have hνC_fin : ν t (B \ E) ≠ ⊤ :=
        ne_top_of_le_ne_top hν_fin (MeasureTheory.measure_mono Set.sdiff_subset)
      have hμE_fin : muSigma t E ≠ ⊤ := ne_top_of_le_ne_top hνE_fin hE_le
      have hμC_fin : muSigma t (B \ E) ≠ ⊤ := ne_top_of_le_ne_top hνC_fin hC_le
      have hreal : (muSigma t E).toReal + (muSigma t (B \ E)).toReal =
          (ν t E).toReal + (ν t (B \ E)).toReal := by
        rw [← ENNReal.toReal_add hμE_fin hμC_fin, ← ENNReal.toReal_add hνE_fin hνC_fin, hsum_eq]
      have h1 : (muSigma t E).toReal ≤ (ν t E).toReal :=
        (ENNReal.toReal_le_toReal hμE_fin hνE_fin).mpr hE_le
      have h2 : (muSigma t (B \ E)).toReal ≤ (ν t (B \ E)).toReal :=
        (ENNReal.toReal_le_toReal hμC_fin hνC_fin).mpr hC_le
      have hEqReal : (ν t E).toReal = (muSigma t E).toReal := by linarith
      exact (ENNReal.toReal_eq_toReal_iff' hνE_fin hμE_fin).mp hEqReal
    · intro t' ht'
      by_contra hne
      have hpos : 0 < ν t' B := pos_iff_ne_zero.mpr hne
      have hfin' : ν t' B ≠ ⊤ := by
        have ht1 : t₀ - r₁ ^ 2 ∈ Set.Ico (t₀ - r₁ ^ 2) t₀ := ⟨le_refl _, by nlinarith⟩
        exact ne_top_of_le_ne_top (hfin _ ht1) (hpost t' ht' _ ht1)
      have hrpos : 0 < (ν t' B).toReal := ENNReal.toReal_pos hne hfin'
      set δ : ℝ := min (r₁ ^ 2 / 2) ((ν t' B).toReal / (2 * (M_S + 1)))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      have hδ_le1 : δ ≤ r₁ ^ 2 / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ (ν t' B).toReal / (2 * (M_S + 1)) := min_le_right _ _
      set t : ℝ := t₀ - δ
      have ht_mem : t ∈ Set.Ico (t₀ - r₁ ^ 2) t₀ := ⟨by nlinarith, by linarith⟩
      have h1 : ν t' B ≤ ENNReal.ofReal (δ * M_S) := by
        calc ν t' B ≤ ν t B := hpost t' ht' t ht_mem
          _ = muSigma t B := hball_eq t ht_mem
          _ ≤ ENNReal.ofReal ((t₀ - t) * M_S) := hdecay t ht_mem
          _ = ENNReal.ofReal (δ * M_S) := by congr 1; ring
      have h2 : (ν t' B).toReal ≤ δ * M_S := by
        have h := (ENNReal.toReal_le_toReal hfin' ENNReal.ofReal_ne_top).mpr h1
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
      have h3 : δ * M_S ≤ (ν t' B).toReal / 2 := by
        have hM1 : M_S ≤ M_S + 1 := by linarith
        have h4 : δ * M_S ≤ ((ν t' B).toReal / (2 * (M_S + 1))) * (M_S + 1) := by
          exact mul_le_mul hδ_le2 hM1 hMS (by positivity)
        have h5 : ((ν t' B).toReal / (2 * (M_S + 1))) * (M_S + 1) = (ν t' B).toReal / 2 := by
          have : M_S + 1 ≠ 0 := by linarith
          field_simp
        linarith
      linarith

end MCFAllTimesUniqueness
