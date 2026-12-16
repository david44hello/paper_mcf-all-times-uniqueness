-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Interpolation on a closed observation disk and backward heat kernels

On a two-dimensional disk, a single scale h controls the price of taking
derivatives as well as the loss in passing from an integral to a uniform
norm. At boundary points both finite differences use the same inward shift.
-/

@[expose] public section

open Real MeasureTheory Set
open scoped ContDiff Topology

namespace MCFAllTimesUniquenessTauCeti.Interpolation

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def disk := Metric.closedBall (0 : Plane) 1

lemma disk_mem {x : Plane} : x ∈ disk ↔ ‖x‖ ≤ 1 := by
  rw [disk, Metric.mem_closedBall, dist_zero_right]

lemma inward {x : Plane} (hx : x ∈ disk) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    let y := (1-h) • x
    Metric.closedBall y h ⊆ disk ∧
    ∀ z ∈ Metric.closedBall y h, ‖z-x‖ ≤ 2*h := by
  have hx' := disk_mem.mp hx
  have hy : ‖(1-h) • x‖ ≤ 1-h := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hh')]
    exact mul_le_of_le_one_right (by linarith) hx'
  have hyx : ‖(1-h) • x - x‖ ≤ h := by
    rw [sub_smul, one_smul, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_of_nonneg hh.le]
    exact mul_le_of_le_one_right hh.le hx'
  constructor
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [disk_mem]
    linarith [norm_sub_norm_le z ((1-h) • x)]
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have htri := dist_triangle z ((1-h) • x) x
    simp only [dist_eq_norm] at htri
    linarith

section SecondDifference

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma remainder {f : Plane → F} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (fderiv ℝ f)) {B : ℝ} (hb : 0 ≤ B)
    (h₂ : ∀ y ∈ disk, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B)
    {x y : Plane} (hx : x ∈ disk) (hy : y ∈ disk) {h : ℝ}
    (hh : 0 < h) (hdist : ‖y-x‖ ≤ 2*h) :
    ‖f y - f x - (fderiv ℝ f x) (y-x)‖ ≤ 4 * B * h^2 := by
  have hc : Convex ℝ disk := convex_closedBall _ _
  have hsub : Convex ℝ (disk ∩ Metric.closedBall x (2*h)) := hc.inter (convex_closedBall _ _)
  have hu (z) (hz : z ∈ disk ∩ Metric.closedBall x (2*h)) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ B * (2*h) := by
    apply (hc.norm_image_sub_le_of_norm_fderiv_le (fun t _ => hd t) h₂ hx hz.1).trans
    exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2) hb
  have hl := hsub.norm_image_sub_le_of_norm_fderiv_le' (fun t _ => hf t) hu
    ⟨hx, Metric.mem_closedBall_self (by positivity)⟩
    ⟨hy, by rwa [Metric.mem_closedBall, dist_eq_norm]⟩
  exact hl.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring))

lemma first_derivative {f : Plane → F} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (fderiv ℝ f)) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₀ : ∀ y ∈ disk, ‖f y‖ ≤ A) (h₂ : ∀ y ∈ disk, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B)
    {x : Plane} (hx : x ∈ disk) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    h * ‖fderiv ℝ f x‖ ≤ 2 * A + 8 * B * h^2 := by
  rw [mul_comm h, ← le_div_iff₀ hh]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := (1-h) • x
  let z := y + h • v
  obtain ⟨hsub, hdist⟩ := inward hx hh hh'
  have hy : y ∈ Metric.closedBall y h := Metric.mem_closedBall_self hh.le
  have hz : z ∈ Metric.closedBall y h := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [z, norm_smul, hv, Real.norm_of_nonneg hh.le]
  let D := fderiv ℝ f x
  let rem := fun w => f w - f x - D (w-x)
  have hr (w) (hw : w ∈ Metric.closedBall y h) : ‖rem w‖ ≤ 4*B*h^2 :=
    remainder hf hd hb h₂ hx (hsub hw) hh (hdist _ hw)
  have he : h • D v = (f z - f y) - (rem z - rem y) := by
    unfold rem
    rw [map_sub, map_sub, show D z = D y + h • D v by unfold z; simp only [map_add, map_smul]]
    abel
  rw [le_div_iff₀ hh, mul_comm, ← Real.norm_of_nonneg hh.le, ← norm_smul]
  change ‖h • D v‖ ≤ _
  rw [he, Real.norm_of_nonneg hh.le]
  apply (norm_sub_le _ _).trans
  linarith [norm_sub_le (f z) (f y), norm_sub_le (rem z) (rem y), hr y hy, hr z hz,
    h₀ y (hsub hy), h₀ z (hsub hz)]

end SecondDifference

lemma higher {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₀ : ∀ y ∈ disk, ‖iteratedFDeriv ℝ k f y‖ ≤ A)
    (h₂ : ∀ y ∈ disk, ‖iteratedFDeriv ℝ (k+2) f y‖ ≤ B)
    {x : Plane} (hx : x ∈ disk) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    h * ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ 2*A + 8*B*h^2 := by
  induction k generalizing F with
  | zero =>
    obtain ⟨h₁, hd⟩ := contDiff_infty_iff_fderiv.mp hf
    rw [zero_add, norm_iteratedFDeriv_one]
    apply first_derivative h₁ (contDiff_infty_iff_fderiv.mp hd).1 ha hb _ _ hx hh hh'
    · intro y hy; simpa using h₀ y hy
    · intro y hy
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact h₂ y hy
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    apply ih (contDiff_infty_iff_fderiv.mp hf).2
    · intro y hy; rw [norm_iteratedFDeriv_fderiv]; exact h₀ y hy
    · intro y hy; rw [norm_iteratedFDeriv_fderiv]; exact h₂ y hy

lemma disk_average {f : Plane → ℝ} (hf : Continuous f) {I : ℝ} (hI : 0 ≤ I)
    (hi : ∫ y in disk, ‖f y‖^2 ≤ I^2) {x : Plane} {h : ℝ} (hh : 0 < h)
    (hsub : Metric.closedBall x h ⊆ disk) :
    ∃ y ∈ Metric.closedBall x h, h * ‖f y‖ ≤ I := by
  let U := Metric.closedBall x h
  have hg : IntegrableOn (fun y => ‖f y‖^2) disk volume :=
    (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hv : volume U = ENNReal.ofReal h ^ 2 * ENNReal.ofReal π :=
    EuclideanSpace.volume_closedBall_fin_two _ _
  have hv' : volume.real U = h ^ 2 * π := by
    rw [measureReal_def, hv, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hh.le, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hv0 : volume U ≠ 0 := by rw [hv]; positivity
  have hvf : volume U ≠ ⊤ := (isCompact_closedBall x h).measure_ne_top
  obtain ⟨y, hy, hle⟩ := exists_le_setAverage hv0 hvf (hg.mono_set hsub)
  rw [setAverage_eq, hv', smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hle
  have hmono := setIntegral_mono_set hg (Filter.Eventually.of_forall fun t => sq_nonneg (‖f t‖))
    (Filter.Eventually.of_forall fun _ hx => hsub hx)
  refine ⟨y, hy, le_of_sq_le_sq ?_ hI⟩
  rw [mul_pow]
  apply le_trans _ (hle.trans (hmono.trans hi))
  rw [mul_comm (h^2) _, ← mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])

lemma zeroth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    {I B : ℝ} (hI : 0 ≤ I) (hi : ∫ y in disk, ‖f y‖^2 ≤ I^2)
    (hb : 0 ≤ B) (h₁ : ∀ y ∈ disk, ‖iteratedFDeriv ℝ 1 f y‖ ≤ B)
    {x : Plane} (hx : x ∈ disk) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    h * ‖f x‖ ≤ I + 2 * h^2 * B := by
  obtain ⟨hsub, hdist⟩ := inward hx hh hh'
  obtain ⟨y, hy, hle⟩ := disk_average hf.continuous hI hi hh hsub
  have hfd (w) (hw : w ∈ disk) : ‖fderiv ℝ f w‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one]; exact h₁ w hw
  have hL := (convex_closedBall (0 : Plane) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (contDiff_infty_iff_fderiv.mp hf).1 t) hfd hx (hsub hy)
  have hp := hL.trans (mul_le_mul_of_nonneg_left (hdist y hy) hb)
  rw [norm_sub_rev] at hp
  linarith [mul_le_mul_of_nonneg_left ((norm_sub_norm_le (f x) (f y)).trans hp) hh.le]

/-! ### Absorbing the intermediate derivatives -/

/-- Scale the estimate at order k down by 4C before using it at order k+1.
This leaves only one half of the unknown on the right. -/
lemma absorb {A B D C I : ℝ} {k : ℕ}
    (hC : 1 ≤ C) (hI : 0 ≤ I) (hD : 0 ≤ D)
    (hprev : ∀ t : ℝ, 0 < t → t ≤ 1 →
      t^(k+1)*A ≤ C*(I + t^(k+2)*B))
    (hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → t*B ≤ 2*A + 8*D*t^2)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    h^(k+2)*B ≤ (4*(4*C)^(k+1)*C + 16) * (I + h^(k+3)*D) := by
  let L := 4*C
  have hL : 0 < L := by unfold L; linarith
  have ht : h/L ≤ 1 := (div_le_iff₀ hL).mpr (by unfold L; linarith)
  have hp := mul_le_mul_of_nonneg_left (hprev (h/L) (by positivity) ht)
    (show 0 ≤ L^(k+1) by positivity)
  have he : L^(k+1)*((h/L)^(k+1)*A) = h^(k+1)*A := by
    rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hL.ne']
  have he' : L^(k+1)*(C*(I+(h/L)^(k+2)*B)) =
      L^(k+1)*C*I + h^(k+2)*B/4 := by
    rw [show C = L/4 by unfold L; ring]
    rw [div_pow, pow_succ L (k+1)]
    field_simp
  rw [he, he'] at hp
  have hmul := mul_le_mul_of_nonneg_left (hstep h hh hh')
    (show 0 ≤ h^(k+1) by positivity)
  have hgoal : h^(k+2)*B ≤ 4*L^(k+1)*C*I + 16*h^(k+3)*D := by
    rw [pow_succ h (k+2), pow_succ h (k+1)]
    rw [pow_succ h (k+1)] at hp
    linarith only [hp, hmul]
  exact hgoal.trans (by
    change _ ≤ (4*L^(k+1)*C + 16) * _
    have hCp : 0 < C := by linarith
    linarith [show 0 ≤ 4*L^(k+1)*C*(h^(k+3)*D) by positivity])

lemma interpolation_step (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : Plane → ℝ) (I h : ℝ) (A : ℕ → ℝ),
      ContDiff ℝ ∞ f → 0 ≤ I → (∫ y in disk, ‖f y‖^2) ≤ I^2 →
      0 < h → h ≤ 1 →
      (∀ i, 0 ≤ A i) →
      (∀ i, ∀ x ∈ disk, ‖iteratedFDeriv ℝ i f x‖ ≤ A i) →
      (∀ i, ∃ x ∈ disk, ‖iteratedFDeriv ℝ i f x‖ = A i) →
      h^(k+1)*A k ≤ C*(I + h^(k+2)*A (k+1)) := by
  induction k with
  | zero =>
    refine ⟨2, by norm_num, ?_⟩
    intro f I h A hf hI hi hh hh' ha hb hmax
    obtain ⟨x, hx, h⟩ := hmax 0
    rw [norm_iteratedFDeriv_zero] at h
    rw [← h, zero_add, zero_add, pow_one]
    linarith [zeroth hf hI hi (ha 1) (hb 1) hx hh hh']
  | succ k ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    have hc : 0 < C := by linarith
    refine ⟨4*(4*C)^(k+1)*C + 16, by linarith [show 0 < 4*(4*C)^(k+1)*C by positivity], ?_⟩
    intro f I h A hf hI hi hh hh' ha hb hmax
    apply absorb hC hI (ha _) (fun t ht ht' => hprev f I t A hf hI hi ht ht' ha hb hmax) _ hh hh'
    intro t ht ht'
    obtain ⟨x, hx, hmax'⟩ := hmax (k+1)
    rw [← hmax']
    exact higher hf k (ha k) (ha (k+2)) (hb k) (hb (k+2)) hx ht ht'

lemma disk_maxima {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ A : ℕ → ℝ, (∀ i, 0 ≤ A i) ∧
      (∀ i, ∀ x ∈ disk, ‖iteratedFDeriv ℝ i f x‖ ≤ A i) ∧
      (∀ i, ∃ x ∈ disk, ‖iteratedFDeriv ℝ i f x‖ = A i) := by
  have hD : IsCompact disk := isCompact_closedBall _ _
  have hne : disk.Nonempty := ⟨0, disk_mem.mpr (by simp)⟩
  have hex (i : ℕ) : ∃ x ∈ disk, IsMaxOn (fun y => ‖iteratedFDeriv ℝ i f y‖) disk x :=
    hD.exists_isMaxOn hne (hf.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  choose x hx hm using hex
  exact ⟨fun i => ‖iteratedFDeriv ℝ i f (x i)‖, fun _ => norm_nonneg _,
    fun i _ hy => hm i hy, fun i => ⟨x i, hx i, rfl⟩⟩

/-- A uniform scale-dependent interpolation estimate on the closed disk,
including its boundary, with no extension estimates outside it. -/
theorem disk_scale (k d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Plane → ℝ) (I B h : ℝ), ContDiff ℝ ∞ f →
      0 ≤ I → (∫ y in disk, ‖f y‖^2) ≤ I^2 → 0 ≤ B →
      (∀ y ∈ disk, ‖iteratedFDeriv ℝ (k+d) f y‖ ≤ B) → 0 < h → h ≤ 1 →
      ∀ x ∈ disk, h^(k+1)*‖iteratedFDeriv ℝ k f x‖ ≤ C*(I + h^(k+d+1)*B) := by
  induction d generalizing k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro f I B h _ hI _ _ hB hh _ x hx
    rw [Nat.add_zero, one_mul]
    exact (mul_le_mul_of_nonneg_left (hB x hx) (by positivity)).trans (le_add_of_nonneg_left hI)
  | succ d ih =>
    obtain ⟨C, hC, hstep⟩ := interpolation_step k
    obtain ⟨D, hD, hrec⟩ := ih (k+1)
    have hc : 0 < C := by linarith
    refine ⟨C*(1+D), by positivity, ?_⟩
    intro f I B h hf hI hi hb hB hh hh' x hx
    obtain ⟨A, ha, hbound, hmax⟩ := disk_maxima hf
    obtain ⟨y, hy, heq⟩ := hmax (k+1)
    rw [show k + d.succ = k + 1 + d by omega] at hB ⊢
    have hhigher := hrec f I B h hf hI hi hb hB hh hh' y hy
    rw [heq] at hhigher
    apply (mul_le_mul_of_nonneg_left (hbound k x hx) (by positivity : 0 ≤ h^(k+1))).trans
    apply (hstep f I h A hf hI hi hh hh' ha hbound hmax).trans
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith [show 0 ≤ h^(k+1+d+1)*B by positivity]

/-- Gagliardo–Nirenberg interpolation with the two-dimensional L²
exponent. The argument allows zero L² norm. -/
theorem disk_interpolation (k m : ℕ) (hkm : k < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Plane → ℝ) (I B : ℝ), ContDiff ℝ ∞ f →
      0 ≤ I → I ≤ 1 → (∫ y in disk, ‖f y‖^2) ≤ I^2 → 0 ≤ B →
      (∀ y ∈ disk, ‖iteratedFDeriv ℝ m f y‖ ≤ B) →
      ∀ x ∈ disk, ‖iteratedFDeriv ℝ k f x‖ ≤
        C*(1+B)*I ^ (1-((k : ℝ)+1)/((m : ℝ)+1)) := by
  obtain ⟨C,hC,hscale⟩ := disk_scale k (m-k)
  rw [Nat.add_sub_of_le hkm.le] at hscale
  refine ⟨C,hC,?_⟩
  intro f I B hf hI hI' hi hb hB x hx
  let α := ((k : ℝ)+1)/((m : ℝ)+1)
  have ha : α < 1 := by
    unfold α
    rw [div_lt_iff₀ (by positivity)]
    linarith [show (k : ℝ) < m by exact_mod_cast hkm]
  have hpoint (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (hit : I ≤ t) :
      ‖iteratedFDeriv ℝ k f x‖ ≤ C*(1+B)*t^(1-α) := by
    let h := t ^ ((m : ℝ)+1)⁻¹
    have hpos : 0 < h := Real.rpow_pos_of_pos ht _
    have hle : h ≤ 1 := Real.rpow_le_one ht.le ht' (by positivity)
    have hm : h^(m+1) = t := by
      rw [← Real.rpow_natCast, Nat.cast_add_one]
      exact Real.rpow_inv_rpow ht.le (by positivity)
    have hk : h^(k+1) = t^α := by
      unfold h α
      rw [← Real.rpow_mul_natCast ht.le, Nat.cast_add_one, div_eq_inv_mul]
    have hp := hscale f t B h hf ht.le (hi.trans (pow_le_pow_left₀ hI hit 2)) hb hB hpos hle x hx
    rw [hm, hk] at hp
    rw [Real.rpow_sub ht, Real.rpow_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  rcases hI.eq_or_lt with heq | hpos
  · subst I
    have ht : Filter.Tendsto (fun t : ℝ => C*(1+B)*t^(1-α)) (𝓝[>] 0)
        (𝓝 (C*(1+B)*(0:ℝ)^(1-α))) :=
      (continuous_const.mul (Real.continuous_rpow_const (by linarith : 0 ≤ 1-α))).continuousWithinAt
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with t h₁ h₂
    exact hpoint t h₁ (le_of_lt h₂) (le_of_lt h₁)
  · exact hpoint I hpos hI' le_rfl

/-- For every requested loss ε, the derivative order m is chosen before
using the uniform high-derivative bound. The same constants apply to the
whole family. -/
theorem observation_interpolation
    (u : ℝ → Plane → ℝ) (I : ℝ → ℝ)
    (hs : ∀ t : ℝ, 1 ≤ t → ContDiff ℝ ∞ (u t))
    (hi : ∀ t : ℝ, 1 ≤ t → 0 ≤ I t ∧ (∫ x in disk, ‖u t x‖^2) ≤ (I t)^2)
    (hb : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      ∀ x ∈ disk, ‖iteratedFDeriv ℝ m (u t) x‖ ≤ B)
    (k : ℕ) {γ ε : ℝ} (hε : 0 < ε) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ θ*γ ≤ ε ∧
      ∀ t : ℝ, 1 ≤ t → ∀ x ∈ disk, ‖iteratedFDeriv ℝ k (u t) x‖ ≤ C * I t ^ (1-θ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (k : ℝ) (((k : ℝ)+1)*γ/ε))
  obtain ⟨hkm, hm'⟩ := max_lt_iff.mp hm
  have hkm' : k < m := by exact_mod_cast hkm
  let θ := ((k : ℝ)+1)/((m : ℝ)+1)
  have hθ : θ < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hθ' : θ*γ ≤ ε := by
    unfold θ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hm'
    linarith
  obtain ⟨A,hA,hint⟩ := disk_interpolation k m hkm'
  obtain ⟨B,hB,hub⟩ := hb m
  obtain ⟨D,hD,huk⟩ := hb k
  refine ⟨max (A*(1+B)) D, θ, hD.trans_le (le_max_right _ _), by unfold θ; positivity,
    hθ, hθ', ?_⟩
  intro t ht x hx
  obtain ⟨hi₀,hi'⟩ := hi t ht
  rcases le_total (I t) 1 with hsmall | hlarge
  · apply (hint (u t) (I t) B (hs t ht) hi₀ hsmall hi' hB.le (hub t ht) x hx).trans
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · apply (huk t ht x hx).trans
    apply (le_max_right _ D).trans
    exact le_mul_of_one_le_right (hD.le.trans (le_max_right _ _))
      (Real.one_le_rpow hlarge (by linarith))

/-- Transfer an L² power decay bound to uniform decay of arbitrary
Fréchet derivatives on the closed chart. -/
theorem observation_decay
    (u : ℝ → Plane → ℝ) (I : ℝ → ℝ)
    (hs : ∀ t : ℝ, 1 ≤ t → ContDiff ℝ ∞ (u t))
    (hi : ∀ t : ℝ, 1 ≤ t → 0 ≤ I t ∧ (∫ x in disk, ‖u t x‖^2) ≤ (I t)^2)
    (hb : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      ∀ x ∈ disk, ‖iteratedFDeriv ℝ m (u t) x‖ ≤ B)
    {C₀ γ : ℝ} (hC : 0 < C₀)
    (hpow : ∀ t : ℝ, 1 ≤ t → I t ≤ C₀ * t ^ (-γ))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x ∈ disk,
      ‖iteratedFDeriv ℝ k (u t) x‖ ≤ C * t ^ (-γ + ε) := by
  obtain ⟨C, θ, hC', _, hθ, hloss, hbound⟩ := observation_interpolation (γ := γ) u I hs hi hb k hε
  refine ⟨C * C₀ ^ (1-θ), by positivity, ?_⟩
  intro t ht x hx
  have ht0 : 0 < t := by linarith
  apply (hbound t ht x hx).trans
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hi t ht).1 (hpow t ht) (by linarith : 0 ≤ 1-θ)) hC'.le).trans
  rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul ht0.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (by positivity)

/-- One decay constant controls every partial derivative through order k
in the given finite family of observation charts. -/
theorem finite_chart_decay {ι : Type*} [Fintype ι]
    (u : ι → ℝ → Plane → ℝ) (I : ℝ → ℝ)
    (hs : ∀ i t, 1 ≤ t → ContDiff ℝ ∞ (u i t))
    (hi : ∀ i t, 1 ≤ t → 0 ≤ I t ∧ (∫ x in disk, ‖u i t x‖^2) ≤ (I t)^2)
    (hb : ∀ i, ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      ∀ x ∈ disk, ‖iteratedFDeriv ℝ m (u i t) x‖ ≤ B)
    {C₀ γ : ℝ} (hC : 0 < C₀) (hpow : ∀ t : ℝ, 1 ≤ t → I t ≤ C₀ * t ^ (-γ))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ j ≤ k, ∀ t : ℝ, 1 ≤ t → ∀ x ∈ disk,
      ‖iteratedFDeriv ℝ j (u i t) x‖ ≤ C * t ^ (-γ + ε) := by
  classical
  choose A hA hbd using fun i j =>
    observation_decay (u i) I (hs i) (hi i) (hb i) hC hpow j hε
  let B (p : ι × Fin (k+1)) := A p.1 p.2.val
  have hB (p) : 0 ≤ B p := (hA _ _).le
  refine ⟨1 + ∑ p, B p, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun p _ => hB p)), ?_⟩
  intro i j hj t ht x hx
  have hp : A i j ≤ ∑ p, B p := Finset.single_le_sum (f := B)
    (fun p _ => hB p) (Finset.mem_univ (i, ⟨j, Nat.lt_succ_of_le hj⟩))
  exact (hbd i j t ht x hx).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (by linarith) _))

end MCFAllTimesUniquenessTauCeti.Interpolation

namespace MCFAllTimesUniquenessTauCeti.Huisken

/-- Two-dimensional backward heat kernel at signed radial coordinate r. -/
noncomputable def kernel (T s r : ℝ) : ℝ :=
  (4 * π * (T-s))⁻¹ * Real.exp (-r^2 / (4*(T-s)))

lemma kernel_time {s T : ℝ} (hs : s < T) (r : ℝ) :
    HasDerivAt (fun t => kernel T t r)
      (((T-s)⁻¹ - r^2 / (4*(T-s)^2)) * kernel T s r) s := by
  have hts : 0 < T-s := sub_pos.mpr hs
  have h := (hasDerivAt_id' s).const_sub T
  have hp := (h.const_mul (4*π)).inv (by dsimp; positivity)
  have he := ((hasDerivAt_const s (-r^2)).div (h.const_mul 4) (by dsimp; positivity)).exp
  convert hp.fun_mul he using 1
  · rfl
  simp only [Pi.div_apply, Pi.inv_apply, kernel]
  field_simp
  ring

lemma kernel_radial {s T : ℝ} (hs : s < T) (r : ℝ) :
    HasDerivAt (kernel T s) (-(r/(2*(T-s))) * kernel T s r) r := by
  have hd := (((hasDerivAt_id' r).pow 2).neg.div_const (4*(T-s))).exp
  convert hd.const_mul (4*π*(T-s))⁻¹ using 1
  · rfl
  simp only [kernel, Pi.neg_apply, Pi.pow_apply]
  have hts : 0 < T-s := sub_pos.mpr hs
  norm_num
  field_simp
  ring

lemma kernel_second {s T : ℝ} (hs : s < T) (r : ℝ) :
    HasDerivAt (deriv (kernel T s))
      ((r^2/(4*(T-s)^2) - (2*(T-s))⁻¹) * kernel T s r) r := by
  have heq : deriv (kernel T s) = fun x => -(x/(2*(T-s))) * kernel T s x :=
    funext fun x => (kernel_radial hs x).deriv
  rw [heq]
  convert ((hasDerivAt_id' r).div_const (2*(T-s))).fun_neg.fun_mul
    (kernel_radial hs r) using 1
  have hts : 0 < T-s := sub_pos.mpr hs
  field_simp
  ring

theorem radial_backward_heat {s T r : ℝ} (hs : s < T) (hr : r ≠ 0) :
    deriv (fun t => kernel T t r) s + deriv (deriv (kernel T s)) r +
      deriv (kernel T s) r / r = 0 := by
  rw [(kernel_time hs r).deriv, (kernel_second hs r).deriv, (kernel_radial hs r).deriv]
  have hts := sub_pos.mpr hs
  field_simp
  ring

/-- Original time as a function of rescaled time. -/
noncomputable def clock (T τ : ℝ) : ℝ := T - Real.exp (-τ)

lemma clock_deriv (T τ : ℝ) : HasDerivAt (clock T) (Real.exp (-τ)) τ := by
  unfold clock
  simpa only [neg_mul, mul_neg, mul_one, neg_neg] using
    ((hasDerivAt_id' τ).fun_neg.exp.const_sub T)

theorem clock_strictMono (T : ℝ) : StrictMono (clock T) := by
  intro x y hxy
  exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hxy)) T

theorem scaled_kernel (T τ r : ℝ) :
    4 * π * Real.exp (-τ) * kernel T (clock T τ) r =
      Real.exp (-((Real.exp (τ/2) * r)^2) / 4) := by
  unfold kernel clock
  rw [sub_sub_cancel, mul_pow, Real.exp_half, Real.sq_sqrt (Real.exp_pos _).le, Real.exp_neg]
  have hp := Real.exp_pos τ
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  congr 1
  field_simp

/-- Change of time variables for a general dissipation density. -/
theorem dissipation_substitution (T a b : ℝ) (D : ℝ → ℝ) :
    (∫ τ in a..b, D (clock T τ) * Real.exp (-τ)) = ∫ s in clock T a..clock T b, D s := by
  exact intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (f := clock T)
    (f' := fun τ => Real.exp (-τ)) (g := D) (by unfold clock; fun_prop)
    (fun τ _ => clock_deriv T τ) (fun τ _ => (Real.exp_pos _).le)

/-- If physical-time monotonicity has an additive error controlled by C
per unit time, the corrected rescaled energy dissipates the full integral. -/
theorem corrected_monotonicity (F D : ℝ → ℝ) (T C : ℝ)
    (hmono : ∀ a b : ℝ, a < b → b < T →
      (∫ s in a..b, D s) ≤ F a - F b + C * (b-a))
    {a b : ℝ} (hab : a < b) :
    (∫ τ in a..b, D (clock T τ) * Real.exp (-τ)) ≤
      (F (clock T a) + C * Real.exp (-a)) - (F (clock T b) + C * Real.exp (-b)) := by
  rw [dissipation_substitution]
  have hb : clock T b < T := sub_lt_self _ (Real.exp_pos _)
  apply (hmono _ _ (clock_strictMono T hab) hb).trans
  unfold clock
  exact le_of_eq (by ring)

/-- Transfer local integrability along the rescaled clock, retain the
entire nonnegative dissipation, and deduce monotonicity of the correction. -/
theorem rescaled_monotonicity (F D : ℝ → ℝ) (T C : ℝ)
    (hD : ∀ s < T, 0 ≤ D s)
    (hmono : ∀ a b : ℝ, a < b → b < T → IntervalIntegrable D volume a b ∧
      (∫ s in a..b, D s) ≤ F a - F b + C * (b-a)) :
    Antitone (fun a => F (clock T a) + C * Real.exp (-a)) ∧
      ∀ a b : ℝ, a < b →
        IntervalIntegrable (fun τ => D (clock T τ) * Real.exp (-τ)) volume a b ∧
        (∫ τ in a..b, D (clock T τ) * Real.exp (-τ)) ≤
          (F (clock T a) + C * Real.exp (-a)) - (F (clock T b) + C * Real.exp (-b)) := by
  have hs (τ : ℝ) : clock T τ < T := sub_lt_self _ (Real.exp_pos _)
  have hbound := fun {a b : ℝ} (hab : a < b) =>
    corrected_monotonicity F D T C (fun _ _ h h' => (hmono _ _ h h').2) hab
  constructor
  · intro a b hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · apply sub_nonneg.mp
      apply le_trans _ (hbound hlt)
      rw [intervalIntegral.integral_of_le hlt.le]
      exact integral_nonneg fun τ => mul_nonneg (hD _ (hs τ)) (Real.exp_pos _).le
  · intro a b hab
    refine ⟨?_, hbound hab⟩
    exact (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (f := clock T) (f' := fun τ => Real.exp (-τ)) (g := D)
      (by unfold clock; fun_prop) (fun τ _ => clock_deriv T τ)
      (fun τ _ => (Real.exp_pos _).le)).mpr
        (hmono _ _ (clock_strictMono T hab) (hs _)).1

/-- Square completion for the two-dimensional trace. Here N is the
normal projection of the displacement and H is the curvature vector.
The term in parentheses in the second summand is the tangential Hessian
trace divided by the kernel. -/
theorem square_completion {s T r : ℝ} (hs : s < T)
    (N H : EuclideanSpace ℝ (Fin 3)) :
    deriv (fun t => kernel T t r) s +
      (-(T-s)⁻¹ + (r^2 - ‖N‖^2) / (4*(T-s)^2)) * kernel T s r -
      kernel T s r * inner ℝ N H / (T-s) - kernel T s r * ‖H‖^2 =
    -kernel T s r * ‖H + (2*(T-s))⁻¹ • N‖^2 := by
  rw [(kernel_time hs r).deriv, norm_add_sq_real, real_inner_smul_right,
    real_inner_comm H N, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (by linarith : 0 ≤ 2*(T-s)))]
  have hts := sub_pos.mpr hs
  field_simp
  ring

end MCFAllTimesUniquenessTauCeti.Huisken
