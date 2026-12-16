-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Proof of Targets 9--10: Constructive Individual and Joint Non-Vacuity Witnesses
-/

public section

open scoped Topology ENNReal MeasureTheory

namespace MCFAllTimesUniqueness

private noncomputable def witnessWhite : WhiteEpsRegInput where
  epsWhite := 1 / 4
  epsWhite_pos := by norm_num
  epsWhite_lt_half := by norm_num
  isShrinkerDensity := fun Θ => Θ = 1
  one_is_shrinker := rfl
  shrinker_ge_one := fun _ h => by linarith
  density_gap := fun _ h _ => h

private noncomputable def witnessEH91 : EH91InteriorInput where
  curvDerivNorm := fun m s t => ((max 0 s)⁻¹ + (Real.sqrt t)⁻¹) ^ (m + 1)
  curvDerivNorm_nonneg := fun m s t => by
    have hs : 0 ≤ max (0 : ℝ) s := le_max_left _ _
    positivity
  graph_deriv_bounds := fun _ _ _ m _ _ _ _ _ =>
    ⟨1, by norm_num, fun s t hs _ => by
      rw [one_mul, max_eq_right (le_of_lt hs)]⟩

private noncomputable def witnessBK24 : BK24AlmostRegularInput ℝ where
  Λ := 1
  Λ_pos := by norm_num
  Treg := Set.univ
  Treg_full := fun j => by simp
  E := fun _ => 0
  E_nonneg := fun _ => le_refl 0
  E_antitone := antitone_const
  E_tendsto_zero := tendsto_const_nhds
  d := fun _ => 0
  d_meas := measurable_const
  d_nonneg := fun _ => le_refl 0
  mono_step := fun _ => by simp
  M := fun _ => 0
  S := 0
  φ := id
  φ_strictMono := strictMono_id
  subseq_tendsto := tendsto_const_nhds

private noncomputable def witnessOAI26 : OAI26StaticInput where
  θ := 1 / 3
  θ_pos := by norm_num
  θ_lt_half := by norm_num
  γ := 1 / 2
  γ_pos := by norm_num
  η := 1 / 12
  c := 1 / 6
  η_pos := by norm_num
  η_lt_c := by norm_num
  c_lt_θ := by norm_num
  C_LS := 1
  C_LS_pos := by norm_num
  epsWeak := 1 / 4
  epsWeak_pos := by norm_num
  isBrakkeTangent := fun ν => ∃ c₀ : MeasureTheory.Measure Vec3, ∀ s : ℝ, s < 0 → ν s = c₀
  all_endpoint_upgrade := by
    intro ν ν₀ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hae s hs
    have hne : MeasureTheory.volume (Set.Iio (0 : ℝ)) ≠ 0 := by
      rw [Real.volume_Iio]
      exact ENNReal.top_ne_zero
    have hex : ∃ s₀ : ℝ, s₀ < 0 ∧ ν s₀ = ν₀ s₀ := by
      by_contra hnone
      push Not at hnone
      have hsub : Set.Iio (0 : ℝ) ⊆ {t | ν t ≠ ν₀ t} := fun t ht => hnone t ht
      have hzero : (MeasureTheory.volume.restrict (Set.Iio (0 : ℝ))) {t | ν t ≠ ν₀ t} = 0 :=
        MeasureTheory.ae_iff.mp hae
      have hvol : MeasureTheory.volume (Set.Iio (0 : ℝ)) = 0 := by
        have h1 : (MeasureTheory.volume.restrict (Set.Iio (0 : ℝ))) (Set.Iio (0 : ℝ)) ≤
            (MeasureTheory.volume.restrict (Set.Iio (0 : ℝ))) {t | ν t ≠ ν₀ t} :=
          MeasureTheory.measure_mono hsub
        rw [hzero, nonpos_iff_eq_zero] at h1
        simp at h1
      exact hne hvol
    rcases hex with ⟨s₀, hs₀, heq₀⟩
    have hc : c₁ = c₂ := by rw [← hc₁ s₀ hs₀, ← hc₂ s₀ hs₀, heq₀]
    rw [hc₁ s hs, hc₂ s hs, hc]

private noncomputable def witnessPC : CurvedPseudolocAndComparisonBridge where
  Λ := 1
  Λ_pos := by norm_num
  υ := 1 / 8
  υ_pos := by norm_num
  υ_lt_quarter := by norm_num
  U := 1 / 2
  U_pos := by norm_num
  U_lt_one := by norm_num
  μ := 1 / 4
  μ_pos := by norm_num
  μ_lt_one := by norm_num
  hSlab := 1 / 4
  hSlab_pos := by norm_num
  A0 := 1
  A0_pos := by norm_num
  comparisonModulus := fun _ => 0
  comparisonModulus_nonneg := fun _ => le_refl 0
  comparisonModulus_tendsto_zero := tendsto_const_nhds

private noncomputable def witnessEU : EuclideanUniquenessBridge ℝ witnessBK24 witnessOAI26 where
  Q := 11 / 10
  Q_gt_one := by norm_num
  ζ := 1 / 20
  ζ_pos := by norm_num
  ζ_lt_tenth := by norm_num
  Q_lt_prop := by
    have h1 := Real.add_one_le_exp (2 / 5 : ℝ)
    linarith
  R_in := 20
  R_in_pos := by norm_num
  E0_small := by simp [witnessBK24]
  discrete_ls := by
    intro j
    simp only [witnessBK24, witnessOAI26, stepAmplitude, sub_self, Real.sqrt_zero, zero_add, one_mul]
    rw [Real.zero_rpow (by norm_num)]
    exact le_of_lt (Real.exp_pos _)
  C_v := 1
  C_v_pos := by norm_num
  step_dist_bound := by intro j; simp [witnessBK24, stepAmplitude]
  ckNorm := fun _ _ => 0
  ck_nonneg := fun _ _ => le_refl 0
  gagliardo_nirenberg := by
    intro k ε hε
    refine ⟨1, by norm_num, min (1 / 2) (ε / (gammaRateExp (pExp witnessOAI26.θ witnessOAI26.c) + 1)),
      ?_, ?_, ?_, ?_⟩
    · have hp : gammaRateExp (pExp witnessOAI26.θ witnessOAI26.c) = 1 / 3 := by
        unfold gammaRateExp pExp witnessOAI26; norm_num
      rw [hp]; positivity
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    · have hp : gammaRateExp (pExp witnessOAI26.θ witnessOAI26.c) = 1 / 3 := by
        unfold gammaRateExp pExp witnessOAI26; norm_num
      rw [hp]
      have hle : min (1 / 2) (ε / ((1 / 3 : ℝ) + 1)) ≤ ε / ((1 / 3 : ℝ) + 1) := min_le_right _ _
      have hmul : min (1 / 2) (ε / ((1 / 3 : ℝ) + 1)) * (1 / 3) ≤
          (ε / ((1 / 3 : ℝ) + 1)) * (1 / 3) := by linarith
      have hval : (ε / ((1 / 3 : ℝ) + 1)) * (1 / 3) = ε / 4 := by ring
      linarith
    · intro m _
      simp only [witnessBK24, dist_self, one_mul]
      exact Real.rpow_nonneg (le_refl 0) _

private noncomputable def witnessIso : CompactShrinkerIsolationBridge where
  x₀ := 0
  t₀ := 0
  R_max := 2
  R_max_eq := by norm_num
  R_max_nonneg := by norm_num
  r₁ := 1
  r₁_pos := by norm_num
  t₂ := 1 / 10
  t₂_ge_t0 := by norm_num
  t₂_le_bound := by norm_num
  ν := fun _ => 0
  muSigma := fun _ => 0
  M_S := 0
  M_S_nonneg := le_refl 0
  Dν := fun _ => 0
  DSigma := fun _ => 0
  muSigma_le_ν := fun _ _ => le_refl 0
  ν_finite := fun _ _ => by simp
  init_eq := rfl
  diss_ge := fun _ _ => le_refl 0
  brakke_ineq := fun _ _ => by simp
  classical_eq := fun _ _ => by simp
  post_mono := fun _ _ _ _ => le_refl 0
  pre_area_decay := fun _ _ => by simp

private noncomputable def witnessCM : CurvedThreeManifoldBridge ℝ witnessOAI26 where
  Λ := 1
  Λ_pos := by norm_num
  Λ_S := 1
  Λ_S_pos := by norm_num
  C₀ := 1
  C₀_pos := by norm_num
  Q := 2
  Q_gt_one := by norm_num
  R_in := 20
  R_in_ge_20 := le_refl 20
  τ_shift := 1
  τ_shift_ge := by norm_num
  τ_shift_pos := by norm_num
  E_tilde := fun _ => 0
  E_tilde_nonneg := fun _ => le_refl 0
  E_tilde_antitone := antitone_const
  E_tilde_tendsto_zero := tendsto_const_nhds
  E_tilde0_small := by norm_num
  curved_discrete_ls := by
    intro j
    simp only [witnessOAI26, stepAmplitude, sub_self, Real.sqrt_zero, zero_add, one_mul]
    rw [Real.zero_rpow (by norm_num)]
    exact add_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
  M := fun _ => 0
  S := 0
  φ := id
  φ_strictMono := strictMono_id
  subseq_tendsto := tendsto_const_nhds
  C_v := 1
  C_v_pos := by norm_num
  curved_step_dist_bound := by
    intro j
    simp only [dist_self, stepAmplitude, sub_self, Real.sqrt_zero, zero_add, one_mul]
    exact le_of_lt (Real.exp_pos _)

/-- Proved Target 9: constructive individual inhabitance of every typed interface structure. -/
theorem nv_individual_mcf_interfaces_proved :
    Nonempty WhiteEpsRegInput ∧
    Nonempty EH91InteriorInput ∧
    Nonempty (BK24AlmostRegularInput ℝ) ∧
    Nonempty OAI26StaticInput ∧
    Nonempty CurvedPseudolocAndComparisonBridge ∧
    Nonempty CompactShrinkerIsolationBridge ∧
    (∃ (bk : BK24AlmostRegularInput ℝ) (oai : OAI26StaticInput),
      Nonempty (EuclideanUniquenessBridge ℝ bk oai)) ∧
    (∃ oai : OAI26StaticInput, Nonempty (CurvedThreeManifoldBridge ℝ oai)) :=
  ⟨⟨witnessWhite⟩, ⟨witnessEH91⟩, ⟨witnessBK24⟩, ⟨witnessOAI26⟩, ⟨witnessPC⟩, ⟨witnessIso⟩,
    ⟨witnessBK24, witnessOAI26, ⟨witnessEU⟩⟩, ⟨witnessOAI26, ⟨witnessCM⟩⟩⟩

/-- Proved Target 10: constructive simultaneous inhabitance of all typed interfaces on a coherent
regular model with nontrivial post-extinction interval `t₀ < t₂`. -/
theorem nv_joint_mcf_interface_proved :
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
  ⟨witnessWhite, witnessEH91, witnessBK24, witnessOAI26, witnessPC, witnessEU, witnessIso,
    witnessCM, witnessWhite.one_is_shrinker, witnessBK24.subseq_tendsto, witnessCM.subseq_tendsto,
    witnessPC.comparisonModulus_tendsto_zero, witnessEU.C_v_pos,
    fun m ϑ hϑ hϑ1 => witnessEH91.graph_deriv_bounds witnessPC.Λ witnessPC.υ ϑ m
      witnessPC.Λ_pos witnessPC.υ_pos witnessPC.υ_lt_quarter hϑ hϑ1,
    by simp [witnessIso]⟩

end MCFAllTimesUniqueness
