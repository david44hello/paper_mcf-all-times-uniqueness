-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Defs.Core
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

open Real MeasureTheory Set Filter
open scoped ENNReal

namespace MCFAllTimesUniqueness.Slices

theorem select_regular : ∀ (Treg : Set ℝ) (d : ℝ → ℝ) (j : ℕ) (a : ℝ),
      0 ≤ a → Measurable d → (∀ τ, 0 ≤ d τ) →
      MeasureTheory.volume (Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) \ Treg) = 0 →
      (∫⁻ τ in Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5), ENNReal.ofReal ((d τ) ^ 2) ≤
        ENNReal.ofReal (a ^ 2)) →
      ∃ τ ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) ∩ Treg,
        d τ ≤ Real.sqrt 5 * a ∧ (a = 0 → d τ = 0) := by
  intro T d j a ha hd hpos hfull hint
  let I := Set.Icc ((j : ℝ) + 1/5) ((j : ℝ) + 2/5)
  let f := fun t => ENNReal.ofReal (d t ^ 2)
  have hv : volume I = ENNReal.ofReal (1/5 : ℝ) := by
    unfold I; rw [Real.volume_Icc]; congr 1; ring
  have hv0 : volume I ≠ 0 := by rw [hv]; positivity
  have hvf : volume I ≠ ⊤ := by rw [hv]; exact ENNReal.ofReal_ne_top
  have hmeas : Measurable f := (hd.pow_const 2).ennreal_ofReal
  have hset := measure_le_setLAverage_pos hv0 hvf hmeas.aemeasurable
  rw [setLAverage_eq] at hset
  have hex : ∃ t ∈ I ∩ T, f t ≤ (∫⁻ s in I, f s) / volume I := by
    by_contra! hn
    apply hset.ne'
    apply measure_mono_null _ hfull
    rintro t ⟨hti, ht⟩
    exact ⟨hti, fun htT => not_lt.mpr ht (hn t ⟨hti, htT⟩)⟩
  obtain ⟨t, ht, h⟩ := hex
  have hb : f t ≤ ENNReal.ofReal (5*a^2) := by
    apply h.trans
    rw [ENNReal.div_le_iff hv0 hvf, hv, ← ENNReal.ofReal_mul (by positivity),
      show 5*a^2*(1/5) = a^2 by ring]
    exact hint
  have hsq : d t ^ 2 ≤ 5*a^2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  have hd' : d t ≤ Real.sqrt 5*a := by
    have he : (Real.sqrt 5*a)^2 = 5*a^2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact le_of_sq_le_sq (hsq.trans_eq he.symm) (by positivity)
  refine ⟨t, ht, hd', ?_⟩
  intro heq
  rw [heq, mul_zero] at hd'
  exact le_antisymm hd' (hpos t)

theorem unit_bound {d : ℝ → ℝ} {a : ℝ} (j : ℕ)
    (ha : 0 ≤ a) (hd : Measurable d) (hpos : ∀ t, 0 ≤ d t)
    (hint : ∫⁻ t in Icc (j : ℝ) (j+1 : ℝ), ENNReal.ofReal (d t ^ 2) ≤ ENNReal.ofReal (a^2)) :
    ∫⁻ t in Icc (j : ℝ) (j+1 : ℝ), ENNReal.ofReal (d t) ≤ ENNReal.ofReal a := by
  let μ := volume.restrict (Icc (j : ℝ) (j+1 : ℝ))
  have hv : μ univ = 1 := by
    unfold μ; rw [Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hd.ennreal_ofReal.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const,
    hv, ENNReal.one_rpow] at hcs
  apply hcs.trans
  simp_rw [ENNReal.ofReal_pow (hpos _)] at hint
  apply (ENNReal.rpow_le_rpow hint (by norm_num : (0 : ℝ) ≤ 1/2)).trans
  rw [ENNReal.ofReal_pow ha, ← ENNReal.rpow_natCast_mul]
  norm_num

theorem integral_tail : ∀ (E : ℕ → ℝ) (d : ℝ → ℝ) (K γ : ℝ),
      0 < K → 0 < γ → Measurable d → (∀ τ, 0 ≤ d τ) →
      Summable (stepAmplitude E) →
      (∀ j : ℕ,
        ∫⁻ s in Set.Icc (j : ℝ) ((j : ℝ) + 1), ENNReal.ofReal ((d s) ^ 2) ≤
          ENNReal.ofReal ((stepAmplitude E j) ^ 2)) →
      (∀ m : ℕ, 1 ≤ m → ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-γ)) →
      ∀ m : ℕ, 1 ≤ m →
        ∫⁻ s in Set.Ici (m : ℝ), ENNReal.ofReal (d s) ≤ ENNReal.ofReal (K * (m : ℝ) ^ (-γ)) := by
  intro E d K γ _ _ hd hpos hsum hunit htail m hm
  let I (j : ℕ) := Set.Icc (↑(m+j) : ℝ) (↑(m+j)+1 : ℝ)
  have hcover : Ici (m : ℝ) ⊆ ⋃ j : ℕ, I j := by
    intro t ht
    change (m : ℝ) ≤ t at ht
    have hn := Nat.le_floor ht
    refine mem_iUnion.mpr ⟨⌊t⌋₊-m, ?_⟩
    unfold I
    rw [Nat.add_sub_of_le hn]
    exact ⟨Nat.floor_le ((Nat.cast_nonneg m).trans ht), (Nat.lt_floor_add_one t).le⟩
  apply (lintegral_mono_set hcover).trans
  apply (lintegral_iUnion_le I _).trans
  have hshift : Summable (fun j => stepAmplitude E (m+j)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff m).mpr hsum
  apply le_trans _ (ENNReal.ofReal_le_ofReal (htail m hm))
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun i => show 0 ≤ stepAmplitude E (m+i) from Real.sqrt_nonneg _) hshift]
  exact ENNReal.tsum_le_tsum fun j => unit_bound (m+j)
    (show 0 ≤ stepAmplitude E (m+j) from Real.sqrt_nonneg _) hd hpos (hunit _)

theorem spacing : ∀ (j : ℕ) (τ₁ τ₂ : ℝ),
      τ₁ ∈ Set.Icc ((j : ℝ) + 1 / 5) ((j : ℝ) + 2 / 5) →
      τ₂ ∈ Set.Icc (((j + 1 : ℕ) : ℝ) + 1 / 5) (((j + 1 : ℕ) : ℝ) + 2 / 5) →
      4 / 5 ≤ τ₂ - τ₁ ∧ τ₂ - τ₁ ≤ 6 / 5 ∧
      1 - Real.exp (-(1 / 5 : ℝ)) ≤ 1 - Real.exp (-(τ₂ - τ₁)) ∧
      1 - Real.exp (-(τ₂ - τ₁)) ≤ 1 - Real.exp (-2) := by
  rintro j x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
  push_cast at hy hy'
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · apply sub_le_sub_left; exact Real.exp_le_exp.mpr (by linarith)
  · apply sub_le_sub_left; exact Real.exp_le_exp.mpr (by linarith)

theorem stop : ∀ L : ℝ, 2 < L → ∃ i : ℕ, ((i : ℝ) + 1 < L ∧ L ≤ (i : ℝ) + 2) ∧
      ∀ τ_i ∈ Set.Icc ((i : ℝ) + 1 / 5) ((i : ℝ) + 2 / 5), L - τ_i ≤ 9 / 5 ∧ L - τ_i < 2 := by
  intro L hL
  let i := ⌈L-2⌉₊
  have h₁ : (i : ℝ) < L-2+1 := Nat.ceil_lt_add_one (by linarith)
  have h₂ : L-2 ≤ i := Nat.le_ceil _
  refine ⟨i, ⟨by linarith, by linarith⟩, ?_⟩
  rintro t ⟨ht, _⟩
  constructor <;> linarith

theorem exponents : ∀ θ p : ℝ, 0 < p → p < θ → θ < 1 / 2 →
      ∃ c η : ℝ, 0 < η ∧ η < c ∧ c < θ ∧ pExp θ c = p := by
  intro θ p hp hpt ht
  let c := (θ-p)/(1-p)
  have h₁ : 0 < 1-p := by linarith
  have hc : 0 < c := div_pos (by linarith) h₁
  have hc' : c < θ := (div_lt_iff₀ h₁).mpr (by nlinarith)
  refine ⟨c, c/2, by linarith, by linarith, hc', ?_⟩
  apply (div_eq_iff (by linarith : 1-c ≠ 0)).mpr
  unfold c; field_simp; ring

theorem interpolation : ∀ (v ck : ℝ → ℝ) (C₀ C_gn γ θ_gn ε : ℝ),
      0 < C₀ → 0 < C_gn → 0 < γ → 0 < θ_gn → θ_gn < 1 → θ_gn * γ ≤ ε →
      (∀ τ, 1 ≤ τ → 0 ≤ v τ) →
      (∀ τ, 1 ≤ τ → v τ ≤ C₀ * τ ^ (-γ)) →
      (∀ τ, 1 ≤ τ → ck τ ≤ C_gn * (v τ) ^ (1 - θ_gn)) →
      ∀ τ, 1 ≤ τ → ck τ ≤ (C_gn * C₀ ^ (1 - θ_gn)) * τ ^ (-γ + ε) := by
  intro v ck A B γ q ε hA hB _ _ hq hε hv hdec hgn t ht
  apply (hgn t ht).trans
  have ht0 : 0 < t := by linarith
  calc
    _ ≤ B * (A * t ^ (-γ)) ^ (1-q) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hv _ ht) (hdec _ ht) (by linarith)) hB.le
    _ = B * A ^ (1-q) * t ^ (-γ*(1-q)) := by
      rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul ht0.le, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
      (by positivity)

theorem cone : ∀ (x₀ : Vec3) (t₀ R τstar c₀ : ℝ), 0 < R → 0 < c₀ →
      (∀ p ∈ backwardParabolicCone x₀ t₀ R (Real.exp (-τstar)),
        τstar < -Real.log (t₀ - p.2) ∧
        ‖Real.exp ((-Real.log (t₀ - p.2)) / 2) • (p.1 - x₀)‖ ≤ R) ∧
      ∃ τ₁ : ℝ, 1 < τ₁ ∧ ∀ τ : ℝ, τ₁ ≤ τ → 2 * R ≤ c₀ * Real.sqrt (Real.log τ) := by
  intro x t R T b hR hb
  constructor
  · rintro p ⟨hp, hp', h⟩
    have hd : 0 < t-p.2 := by linarith
    have hlog := Real.log_lt_log hd (by linarith : t-p.2 < Real.exp (-T))
    rw [Real.log_exp] at hlog
    refine ⟨by linarith, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_div, Real.exp_neg,
      Real.exp_half, Real.exp_log hd, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hd), mul_comm]
    exact h
  · let t₁ := Real.exp ((2*R/b)^2)
    have hx : 1 < t₁ := Real.one_lt_exp_iff.mpr (by positivity)
    refine ⟨t₁, hx, ?_⟩
    intro τ hτ
    have h := Real.log_le_log (Real.exp_pos _) hτ
    rw [Real.log_exp] at h
    have hs := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (by positivity)] at hs
    exact (div_le_iff₀ hb).mp hs |>.trans_eq (mul_comm _ _)

end MCFAllTimesUniqueness.Slices
