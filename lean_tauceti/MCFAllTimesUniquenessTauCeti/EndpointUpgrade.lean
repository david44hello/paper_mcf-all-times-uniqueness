-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Uniqueness of negative-time representatives

A one-sided integrated bound, with any locally integrable majorant for each
fixed nonnegative compact test, suffices to recover all the exceptional slices
when the reference family is weakly continuous. No continuity of the competing
family is required.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal Pointwise NNReal ContDiff

namespace MCFAllTimesUniquenessTauCeti.Endpoints

abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

lemma good_time {P : ℝ → Prop} (h : ∀ᵐ s ∂volume.restrict (Iio (0 : ℝ)), P s)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) : ∃ s ∈ Ioo a b, P s := by
  have hnull := ae_iff.mp ((ae_restrict_iff' measurableSet_Iio).mp h)
  by_contra! hf
  apply (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
  apply measure_mono_null _ hnull
  exact fun s hs hp => hf s hs (hp (hs.2.trans_le hb))

theorem scalar {u v g : ℝ → ℝ}
    (hcont : ContinuousOn v (Iio 0))
    (hint : ∀ a b : ℝ, a < b → b < 0 → IntervalIntegrable g volume a b)
    (hineq : ∀ a b : ℝ, a < b → b < 0 → u b - u a ≤ ∫ r in a..b, g r)
    (hae : ∀ᵐ s ∂volume.restrict (Iio (0 : ℝ)), u s = v s) {s : ℝ} (hs : s < 0) :
    u s = v s := by
  let G (x : ℝ) := ∫ r in s..x, g r
  have h₁ : s-1 < s := by linarith
  have h₂ : s < s/2 := by linarith
  have h₃ : s/2 < 0 := by linarith
  have hG : ContinuousAt G s := by
    have hh := intervalIntegral.continuousOn_primitive_interval'
      (hint (s-1) (s/2) (h₁.trans h₂) h₃)
      (show s ∈ uIcc (s-1) (s/2) from Icc_subset_uIcc ⟨h₁.le, h₂.le⟩)
    exact hh.continuousAt (mem_of_superset (Icc_mem_nhds h₁ h₂) Icc_subset_uIcc)
  have hz : G s = 0 := intervalIntegral.integral_same
  have hv := (hcont.continuousAt (Iio_mem_nhds hs)).sub hG
  change ContinuousAt (fun x => v x - G x) s at hv
  rcases lt_trichotomy (u s) (v s) with h | h | h
  · have hnb : {t | u s < v t - G t} ∈ 𝓝 s :=
      hv (Ioi_mem_nhds (show u s < v s - G s by simpa [hz] using h))
    obtain ⟨a, b, ⟨has, hsb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnb
    obtain ⟨t, ⟨hst, ht⟩, heq⟩ := good_time hae (lt_min hsb hs) (min_le_right b 0)
    have hlt : u s < v t - G t := hsub ⟨has.trans hst, (lt_min_iff.mp ht).1⟩
    have hu : u t - u s ≤ G t := hineq _ _ hst (lt_min_iff.mp ht).2
    linarith
  · exact h
  · have hnb : {t | v t - G t < u s} ∈ 𝓝 s :=
      hv (Iio_mem_nhds (show v s - G s < u s by simpa [hz] using h))
    obtain ⟨a, b, ⟨has, hsb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnb
    obtain ⟨t, ⟨hat, hts⟩, heq⟩ := good_time hae has hs.le
    have hlt : v t - G t < u s := hsub ⟨hat, hts.trans hsb⟩
    have hu : u s - u t ≤ -G t := by
      unfold G; rw [← intervalIntegral.integral_symm]
      exact hineq _ _ hts hs
    linarith

lemma compact_mass_le {μ ν : Measure Vec3}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (htest : ∀ f : Vec3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν)
    {K : Set Vec3} (hK : IsCompact K) : μ K ≤ ν K := by
  by_contra! h
  obtain ⟨U, hKU, hU, hlt⟩ := K.exists_isOpen_lt_of_lt (μ K) h
  obtain ⟨V, hV, hKV, hc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨f, hf, hr, hs, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (hU.inter hV) hK.isClosed (subset_inter hKU hKV)
  have hcs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hc
      (hs.subset.trans (inter_subset_right.trans subset_closure))
  have hn (x : Vec3) : 0 ≤ f x := (hr (mem_range_self x)).1
  have heq : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf.continuous.integrable_of_hasCompactSupport hcs)
      (Eventually.of_forall hn), htest f hf hcs hn]
    exact ofReal_integral_eq_lintegral_ofReal (hf.continuous.integrable_of_hasCompactSupport hcs)
      (Eventually.of_forall hn)
  apply hlt.not_ge
  calc
    μ K = ∫⁻ x, K.indicator (1 : Vec3 → ℝ≥0∞) x ∂μ := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
      apply lintegral_mono
      exact indicator_le (fun x hx => by simp [(hone x).mp hx])
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂ν := heq
    _ ≤ ∫⁻ x, U.indicator (1 : Vec3 → ℝ≥0∞) x ∂ν := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx, Pi.one_apply]
        exact ENNReal.ofReal_le_one.mpr (hr (mem_range_self x)).2
      · have hz : f x = 0 := by
          by_contra hne
          exact hx (show x ∈ U ∩ V from hs ▸ (show x ∈ Function.support f from hne)).1
        simp [hz, hx]
    _ = ν U := lintegral_indicator_one hU.measurableSet

/-- Area scaling in dimension two. -/
noncomputable def shrinking (base : Measure Vec3) (s : ℝ) : Measure Vec3 :=
  ENNReal.ofReal (-s) • base.map (fun x => Real.sqrt (-s) • x)

lemma preimage_bound {K : Set Vec3} {R c d : ℝ}
    (hK : K ⊆ Metric.closedBall (0 : Vec3) R) (hc : 0 < c) (hd : c ≤ d) :
    (fun x => d • x) ⁻¹' K ⊆ Metric.closedBall (0 : Vec3) (R/c) := by
  intro x hx
  have h := hK (show d • x ∈ K from hx)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hc.le.trans hd)] at h
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans h

lemma shrinking_finite (base : Measure Vec3) [IsFiniteMeasureOnCompacts base]
    {s : ℝ} (hs : s < 0) : IsFiniteMeasureOnCompacts (shrinking base s) := by
  refine ⟨?_⟩
  intro K hK
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  have hc := Real.sqrt_pos.mpr (neg_pos.mpr hs)
  rw [shrinking, Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hK.measurableSet]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono (preimage_bound hR hc le_rfl)).trans_lt (isCompact_closedBall _ _).measure_lt_top)

theorem shrinking_continuous (base : Measure Vec3) [IsFiniteMeasureOnCompacts base]
    {f : Vec3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContinuousOn (fun s => ∫ x, f x ∂shrinking base s) (Iio 0) := by
  have eqn (s : ℝ) (hs : s ∈ Iio (0 : ℝ)) :
      -s * (∫ x, f (Real.sqrt (-s) • x) ∂base) = ∫ x, f x ∂shrinking base s := by
    rw [shrinking, integral_smul_measure, integral_map (by fun_prop) hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal (neg_nonneg.mpr (le_of_lt hs)), smul_eq_mul]
  refine ContinuousOn.congr (f := fun s => -s * (∫ x, f (Real.sqrt (-s) • x) ∂base))
    (continuousOn_id.neg.mul ?_) (fun s hs => (eqn s hs).symm)
  intro s hs
  change s < 0 at hs
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hc.isCompact.isBounded
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  let c := Real.sqrt (-s) / 2
  have hpos : 0 < Real.sqrt (-s) := Real.sqrt_pos.mpr (neg_pos.mpr hs)
  have hc' : 0 < c := by unfold c; positivity
  have hnear : ∀ᶠ t in 𝓝 s, c < Real.sqrt (-t) :=
    continuousAt_const.eventually_lt (by fun_prop : ContinuousAt (fun t : ℝ => Real.sqrt (-t)) s)
      (by dsimp [c]; linarith)
  let V := Metric.closedBall (0 : Vec3) (R/c)
  have hV : IsCompact V := isCompact_closedBall _ _
  have hi : Integrable (V.indicator (fun _ : Vec3 => M)) base :=
    (continuousOn_const.integrableOn_compact hV).integrable_indicator hV.measurableSet
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (F := fun t x => f (Real.sqrt (-t) • x))
    (Eventually.of_forall fun t => (show Continuous (fun x : Vec3 => f (Real.sqrt (-t) • x))
      by fun_prop).aestronglyMeasurable) ?_ hi (Eventually.of_forall fun _ => by fun_prop)
  filter_upwards [hnear] with t ht
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx]; exact hM _
  · have hn : Real.sqrt (-t) • x ∉ tsupport f :=
      fun h => hx (preimage_bound hR hc' ht.le h)
    rw [image_eq_zero_of_notMem_tsupport hn, norm_zero, indicator_of_notMem hx]

/-- All negative times, including the exceptional representatives in the
weak convergence statement. The upper bound uses both endpoints of every
interval, whereas its integrand need only be locally integrable. -/
theorem all_endpoints (μ : ℝ → Measure Vec3) (base : Measure Vec3)
    [IsFiniteMeasureOnCompacts base] (hμ : ∀ s : ℝ, s < 0 → IsFiniteMeasureOnCompacts (μ s))
    (hbr : ∀ f : Vec3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∃ g : ℝ → ℝ,
        (∀ a b : ℝ, a < b → b < 0 → IntervalIntegrable g volume a b) ∧
        (∀ a b : ℝ, a < b → b < 0 →
          (∫ x, f x ∂μ b) - (∫ x, f x ∂μ a) ≤ ∫ r in a..b, g r))
    (hae : ∀ᵐ s ∂volume.restrict (Iio (0 : ℝ)), μ s = shrinking base s) :
    ∀ s : ℝ, s < 0 → μ s = shrinking base s := by
  intro s hs
  let := hμ s hs
  let := shrinking_finite base hs
  have heq (f : Vec3 → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) :
      (∫ x, f x ∂μ s) = ∫ x, f x ∂shrinking base s := by
    obtain ⟨g, hi, hb⟩ := hbr f hf hc hn
    refine scalar (u := fun t => ∫ x, f x ∂μ t)
      (shrinking_continuous base hf.continuous hc) hi hb ?_ hs
    filter_upwards [hae] with t ht
    rw [ht]
  apply Measure.OuterRegular.ext_isOpen
  intro U hU
  refine Measure.InnerRegularWRT.eq_of_innerRegularWRT_of_forall_eq Measure.Regular.innerRegular
    Measure.Regular.innerRegular ?_ hU
  intro K hK
  exact le_antisymm (compact_mass_le heq hK)
    (compact_mass_le (fun f hf hc hn => (heq f hf hc hn).symm) hK)

lemma hausdorff_shrinking (S : Set Vec3) {s : ℝ} (hs : s < 0) :
    shrinking (μH[2].restrict S) s = μH[2].restrict (Real.sqrt (-s) • S) := by
  have hpos := Real.sqrt_pos.mpr (neg_pos.mpr hs)
  have heq : (‖Real.sqrt (-s)‖₊ : ℝ≥0) ^ (2 : ℝ) = Real.toNNReal (-s) := by
    apply NNReal.eq
    rw [NNReal.coe_rpow, coe_nnnorm, Real.norm_of_nonneg hpos.le, Real.rpow_two,
      Real.sq_sqrt (neg_nonneg.mpr hs.le), Real.coe_toNNReal _ (neg_nonneg.mpr hs.le)]
  ext A hA
  let T : Vec3 → Vec3 := fun x => Real.sqrt (-s) • x
  have hT : Measurable T := by unfold T; fun_prop
  change (ENNReal.ofReal (-s) • (μH[2].restrict S).map T) A = (μH[2].restrict (T '' S)) A
  rw [Measure.smul_apply, Measure.map_apply hT hA, Measure.restrict_apply (hT hA),
    Measure.restrict_apply hA, ← image_preimage_inter]
  change _ = μH[2] (Real.sqrt (-s) • (T ⁻¹' A ∩ S))
  rw [Measure.hausdorffMeasure_smul₀ (by norm_num) hpos.ne', heq]
  rfl

/-- The spatial test integrand of the integrated Brakke inequality. -/
noncomputable def rate (μ : ℝ → Measure Vec3) (H : ℝ → Vec3 → Vec3)
    (f : Vec3 → ℝ) (r : ℝ) : ℝ :=
  ∫ x, (fderiv ℝ f x) (H r x) - f x * ‖H r x‖ ^ 2 ∂μ r

/-- The all-endpoint step for a two-dimensional homothetically shrinking
Hausdorff measure in three-space. Assumptions on the left-hand family are
local finiteness, local integrability of the spatial test integrands and
the Brakke inequality on every closed time slab with negative endpoints. -/
theorem all_negative_times (S : Set Vec3) (μ : ℝ → Measure Vec3) (H : ℝ → Vec3 → Vec3)
    (hS : IsFiniteMeasureOnCompacts (μH[2].restrict S))
    (hμ : ∀ s : ℝ, s < 0 → IsFiniteMeasureOnCompacts (μ s))
    (hbr : ∀ f : Vec3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ a b : ℝ, a < b → b < 0 →
        IntervalIntegrable (rate μ H f) volume a b ∧
        (∫ x, f x ∂μ b) - (∫ x, f x ∂μ a) ≤ ∫ r in a..b, rate μ H f r)
    (hae : ∀ᵐ s ∂volume.restrict (Iio (0 : ℝ)), μ s = μH[2].restrict (Real.sqrt (-s) • S)) :
    ∀ s : ℝ, s < 0 → μ s = μH[2].restrict (Real.sqrt (-s) • S) := by
  intro s hs
  rw [← hausdorff_shrinking S hs]
  refine all_endpoints μ _ hμ ?_ ?_ s hs
  · intro f hf hc hn
    have h := hbr f hf hc hn
    exact ⟨rate μ H f, fun a b hab hb => (h a b hab hb).1, fun a b hab hb => (h a b hab hb).2⟩
  · filter_upwards [hae, ae_restrict_mem measurableSet_Iio] with r hr hr0
    exact hr.trans (hausdorff_shrinking S hr0).symm

lemma rate_integrable {μ : ℝ → Measure Vec3} {H : ℝ → Vec3 → Vec3}
    {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {a b : ℝ}
    (hsp : ∀ᵐ s ∂volume.restrict (uIoc a b),
      IntegrableOn (fun x => 1 + ‖H s x‖^2) (tsupport f) (μ s))
    (hkin : IntervalIntegrable
      (fun s => ∫ x in tsupport f, 1 + ‖H s x‖^2 ∂μ s) volume a b)
    (hm : AEStronglyMeasurable (rate μ H f) (volume.restrict (uIoc a b))) :
    IntervalIntegrable (rate μ H f) volume a b := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨D, hD⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hD0 := (norm_nonneg _).trans (hD 0)
  apply (hkin.const_mul (D + M)).mono_fun' hm
  filter_upwards [hsp] with s hi
  change ‖rate μ H f s‖ ≤ (D + M) * ∫ x in tsupport f, 1 + ‖H s x‖^2 ∂μ s
  unfold rate
  rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
    (f := fun x => (fderiv ℝ f x) (H s x) - f x * ‖H s x‖^2) (μ := μ s) (by
      intro x hx
      have hzero : fderiv ℝ f x = 0 := by
        by_contra hn
        exact hx (support_fderiv_subset ℝ hn)
      simp [hzero, image_eq_zero_of_notMem_tsupport hx])]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  apply Eventually.of_forall
  intro x
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ D * ‖H s x‖ + M * ‖H s x‖^2 :=
      add_le_add (((fderiv ℝ f x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _))
    _ ≤ _ := by
      have hh : ‖H s x‖ ≤ 1 + ‖H s x‖^2 := by nlinarith [sq_nonneg (‖H s x‖-1)]
      linarith [mul_le_mul_of_nonneg_left hh hD0]

/-- It suffices to impose local mass and squared curvature control on compact
sets, measurability of test integrals, and the spatial Brakke inequalities.
The competitor need not satisfy a transport equality. -/
theorem all_negative_times_of_local_energy
    (S : Set Vec3) (μ : ℝ → Measure Vec3) (H : ℝ → Vec3 → Vec3)
    (hS : IsFiniteMeasureOnCompacts (μH[2].restrict S))
    (hμ : ∀ s : ℝ, s < 0 → IsFiniteMeasureOnCompacts (μ s))
    (hkin : ∀ K : Set Vec3, IsCompact K → ∀ a b : ℝ, a < b → b < 0 →
      (∀ᵐ s ∂volume.restrict (Ioc a b),
        IntegrableOn (fun x => 1 + ‖H s x‖^2) K (μ s)) ∧
      IntervalIntegrable (fun s => ∫ x in K, 1 + ‖H s x‖^2 ∂μ s) volume a b)
    (hbr : ∀ f : Vec3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ a b : ℝ, a < b → b < 0 →
        AEStronglyMeasurable (rate μ H f) (volume.restrict (Ioc a b)) ∧
        (∫ x, f x ∂μ b) - (∫ x, f x ∂μ a) ≤ ∫ r in a..b, rate μ H f r)
    (hae : ∀ᵐ s ∂volume.restrict (Iio (0 : ℝ)), μ s = μH[2].restrict (Real.sqrt (-s) • S)) :
    ∀ s : ℝ, s < 0 → μ s = μH[2].restrict (Real.sqrt (-s) • S) := by
  refine all_negative_times S μ H hS hμ ?_ hae
  intro f hf hc hn a b hab hb
  obtain ⟨hm, hle⟩ := hbr f hf hc hn a b hab hb
  obtain ⟨hsp, ht⟩ := hkin _ hc.isCompact a b hab hb
  rw [← uIoc_of_le hab.le] at hm hsp
  exact ⟨rate_integrable hf hc hsp ht hm, hle⟩


/-! ### Identification from spacetime convergence -/


lemma local_eval {u g : ℝ → ℝ}
    (hint : ∀ a b : ℝ, a < b → b < 0 → IntervalIntegrable g volume a b)
    (hineq : ∀ a b : ℝ, a < b → b < 0 → u b - u a ≤ ∫ r in a..b, g r) :
    LocallyIntegrableOn u (Iio 0) volume := by
  intro s hs
  change s < 0 at hs
  let a := s-1
  let b := s/2
  have has : a < s := by unfold a; linarith
  have hsb : s < b := by unfold b; linarith
  have hb : b < 0 := by unfold b; linarith
  have hab := has.trans hsb
  have hi := hint a b hab hb
  let F (t : ℝ) := ∫ r in a..t, g r
  have hcont : ContinuousOn F (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rwa [uIcc_of_le hab.le] at h
  have hanti : AntitoneOn (fun t => u t - F t) (Icc a b) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    have hy0 := hy.2.trans_lt hb
    have hl : IntervalIntegrable g volume a x := hi.mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc le_rfl hx.2)
    have heq : F x + (∫ r in x..y, g r) = F y :=
      intervalIntegral.integral_add_adjacent_intervals hl (hint _ _ hxy hy0)
    linarith [hineq _ _ hxy hy0]
  refine ⟨Icc a b, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds has hsb), ?_⟩
  have hu := (hanti.integrableOn_isCompact (μ := volume) isCompact_Icc).add
    (hcont.integrableOn_compact isCompact_Icc)
  simpa only [Pi.add_def, sub_add_cancel] using hu

lemma weighted_integrable {u g : ℝ → ℝ} (hu : LocallyIntegrableOn u (Iio 0) volume)
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ Iio 0) :
    Integrable (fun t => g t * u t) volume := by
  have hsub : Function.support (fun t => g t * u t) ⊆ tsupport g := by
    intro t ht
    by_contra hn
    exact ht (by simp [image_eq_zero_of_notMem_tsupport hn])
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  exact IntegrableOn.continuousOn_mul hg.continuousOn
    (hu.integrableOn_compact_subset hs hc.isCompact) hc.isCompact

/-- Space-time test agreement and a one-sided time derivative bound give
pointwise equality of the two time representatives. -/
theorem scalar_distribution {u v g : ℝ → ℝ}
    (hcont : ContinuousOn v (Iio 0))
    (hint : ∀ a b : ℝ, a < b → b < 0 → IntervalIntegrable g volume a b)
    (hineq : ∀ a b : ℝ, a < b → b < 0 → u b - u a ≤ ∫ r in a..b, g r)
    (htest : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ Iio 0 →
      (∫ t, w t * u t) = ∫ t, w t * v t) {s : ℝ} (hs : s < 0) :
    u s = v s := by
  have hu := local_eval hint hineq
  have hv := hcont.locallyIntegrableOn (μ := volume) measurableSet_Iio
  apply scalar hcont hint hineq _ hs
  have hz : ∀ᵐ t ∂volume, t ∈ Iio (0 : ℝ) → (u-v) t = 0 := by
    apply isOpen_Iio.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu.sub hv)
    intro w hw hc hsub
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (weighted_integrable hu hw.continuous hc hsub)
      (weighted_integrable hv hw.continuous hc hsub), htest w hw hc hsub, sub_self]
  apply (ae_restrict_iff' measurableSet_Iio).mpr
  filter_upwards [hz] with t ht h
  exact sub_eq_zero.mp (ht h)

lemma spacetime_limit (ν : ℕ → ℝ → Measure Vec3) {f : Vec3 → ℝ} {v : ℝ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hmeas : ∀ i, AEStronglyMeasurable (fun s => ∫ x, f x ∂ν i s) volume)
    (hmass : ∀ (K : Set Vec3) (J : Set ℝ), IsCompact K → IsCompact J → J ⊆ Iio 0 →
      ∃ A : ℝ, ∀ᶠ i in atTop, ∀ s ∈ J, ν i s K ≤ ENNReal.ofReal A)
    (hslice : ∀ s : ℝ, s < 0 → Tendsto (fun i => ∫ x, f x ∂ν i s) atTop (𝓝 (v s)))
    {w : ℝ → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) (hwneg : tsupport w ⊆ Iio 0) :
    Tendsto (fun i => ∫ s, w s * (∫ x, f x ∂ν i s)) atTop (𝓝 (∫ s, w s * v s)) := by
  obtain ⟨A, hA⟩ := hmass _ _ hc.isCompact hwc.isCompact hwneg
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hbound : Integrable (fun s => ‖w s‖ * (M * (ENNReal.ofReal A).toReal)) volume :=
    (hw.integrable_of_hasCompactSupport hwc).norm.mul_const _
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall (fun i => hw.aestronglyMeasurable.mul (hmeas i))) ?_ hbound ?_
  · filter_upwards [hA] with i hi
    apply Eventually.of_forall
    intro s
    rw [norm_mul]
    by_cases hs : s ∈ tsupport w
    · have hfin := (hi s hs).trans_lt ENNReal.ofReal_lt_top
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x h => image_eq_zero_of_notMem_tsupport (f := f) h)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_setIntegral_le_of_norm_le_const hfin (fun x _ => hM x)).trans
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hi s hs)) hM0
    · simp [image_eq_zero_of_notMem_tsupport hs]
  · apply Eventually.of_forall
    intro s
    by_cases hs : s ∈ tsupport w
    · exact tendsto_const_nhds.mul (hslice s (hwneg hs))
    · simp [image_eq_zero_of_notMem_tsupport hs]

/-- Identification of every negative-time measure of a spacetime limit.
The same rescalings converge slice by slice to the shrinking reference.
Only uniform local mass bounds on compact spacetime boxes are needed for
passing to products of spatial and temporal tests. -/
theorem all_negative_times_of_spacetime_limit
    (S : Set Vec3) (μ : ℝ → Measure Vec3) (H : ℝ → Vec3 → Vec3)
    (ν : ℕ → ℝ → Measure Vec3)
    (hS : IsFiniteMeasureOnCompacts (μH[2].restrict S))
    (hμ : ∀ s : ℝ, s < 0 → IsFiniteMeasureOnCompacts (μ s))
    (hkin : ∀ K : Set Vec3, IsCompact K → ∀ a b : ℝ, a < b → b < 0 →
      (∀ᵐ s ∂volume.restrict (Ioc a b),
        IntegrableOn (fun x => 1 + ‖H s x‖^2) K (μ s)) ∧
      IntervalIntegrable (fun s => ∫ x in K, 1 + ‖H s x‖^2 ∂μ s) volume a b)
    (hbr : ∀ f : Vec3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ a b : ℝ, a < b → b < 0 →
        AEStronglyMeasurable (rate μ H f) (volume.restrict (Ioc a b)) ∧
        (∫ x, f x ∂μ b) - (∫ x, f x ∂μ a) ≤ ∫ r in a..b, rate μ H f r)
    (hmass : ∀ (K : Set Vec3) (J : Set ℝ), IsCompact K → IsCompact J → J ⊆ Iio 0 →
      ∃ A : ℝ, ∀ᶠ i in atTop, ∀ s ∈ J, ν i s K ≤ ENNReal.ofReal A)
    (hlim : ∀ f : Vec3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∀ i, AEStronglyMeasurable (fun s => ∫ x, f x ∂ν i s) volume) ∧
      (∀ s : ℝ, s < 0 → Tendsto (fun i => ∫ x, f x ∂ν i s) atTop
        (𝓝 (∫ x, f x ∂μH[2].restrict (Real.sqrt (-s) • S)))) ∧
      (∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ Iio 0 →
        Tendsto (fun i => ∫ s, w s * (∫ x, f x ∂ν i s)) atTop
          (𝓝 (∫ s, w s * (∫ x, f x ∂μ s))))) :
    ∀ s : ℝ, s < 0 → μ s = μH[2].restrict (Real.sqrt (-s) • S) := by
  intro s hs
  let base : Measure Vec3 := μH[2].restrict S
  let : IsFiniteMeasureOnCompacts base := hS
  let := hμ s hs
  let := shrinking_finite base hs
  rw [← hausdorff_shrinking S hs]
  have heq (f : Vec3 → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) :
      (∫ x, f x ∂μ s) = ∫ x, f x ∂shrinking base s := by
    obtain ⟨hmeas, hslice, hst⟩ := hlim f hf hc hn
    refine scalar_distribution (u := fun t => ∫ x, f x ∂μ t) (g := rate μ H f)
      (shrinking_continuous base hf.continuous hc) ?_ ?_ ?_ hs
    · intro a b hab hb
      obtain ⟨hsp, ht⟩ := hkin _ hc.isCompact a b hab hb
      have hrate := (hbr f hf hc hn a b hab hb).1
      rw [← uIoc_of_le hab.le] at hsp hrate
      exact rate_integrable hf hc hsp ht hrate
    · exact fun a b hab hb => (hbr f hf hc hn a b hab hb).2
    · intro w hw hwc hwneg
      apply tendsto_nhds_unique (hst w hw hwc hwneg)
      apply spacetime_limit ν hf.continuous hc hmeas hmass _ hw.continuous hwc hwneg
      intro r hr
      unfold base
      rw [hausdorff_shrinking S hr]
      exact hslice r hr
  apply Measure.OuterRegular.ext_isOpen
  intro U hU
  refine Measure.InnerRegularWRT.eq_of_innerRegularWRT_of_forall_eq Measure.Regular.innerRegular
    Measure.Regular.innerRegular ?_ hU
  intro K hK
  exact le_antisymm (compact_mass_le heq hK)
    (compact_mass_le (fun f hf hc hn => (heq f hf hc hn).symm) hK)

end MCFAllTimesUniquenessTauCeti.Endpoints
