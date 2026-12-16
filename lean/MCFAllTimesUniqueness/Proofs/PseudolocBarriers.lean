-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Proof of Engine 2: Density-Gap Rigidity, Point-Picking, and Shrinking-Sphere Barriers (Theorem 1.1)
-/

public section

namespace MCFAllTimesUniqueness

private lemma density_gap_rigidity
    (isShrinker : ℝ → Prop) (k : ℕ) (Θ εW : ℝ)
    (hk : 1 ≤ k) (hε : 0 < εW) (hεhalf : εW < 1 / 2)
    (hS : isShrinker Θ) (hΘ : 1 ≤ Θ)
    (hprod : (k : ℝ) * Θ < 1 + εW)
    (hgap : ∀ Θ' : ℝ, isShrinker Θ' → Θ' < 1 + εW → Θ' = 1) :
    k = 1 ∧ Θ = 1 := by
  have hk_lt_two : k < 2 := by
    by_contra hge
    push Not at hge
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    have hmul : (2 : ℝ) ≤ (k : ℝ) * Θ := by nlinarith
    linarith
  have hk1 : k = 1 := by omega
  subst hk1
  have hΘlt : Θ < 1 + εW := by simpa using hprod
  exact ⟨rfl, hgap Θ hS hΘlt⟩

private lemma point_picking_bound
    (M ρ lam_i : ℝ) (hM : 0 < M) (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (_hlam : 0 ≤ lam_i) (hnear : M / 2 ≤ ρ * lam_i) :
    M / 2 ≤ lam_i * ρ ∧ 2 * M ≤ lam_i ∧
      ∀ (dY KY : ℝ), ρ / 2 ≤ dY → 0 ≤ KY → dY * KY ≤ M → KY ≤ 4 * lam_i := by
  refine ⟨by linarith, ?_, ?_⟩
  · have h1 : M / 2 ≤ (1 / 4) * lam_i := by nlinarith
    linarith
  · intro dY KY hdY hKY hMKY
    have h1 : (ρ / 2) * KY ≤ dY * KY := by nlinarith
    have h2 : (ρ / 2) * KY ≤ M := le_trans h1 hMKY
    have h3 : ρ * KY ≤ 2 * M := by linarith
    have h4 : ρ * KY ≤ 4 * (ρ * lam_i) := by linarith
    have h5 : ρ * (4 * lam_i - KY) ≥ 0 := by linarith
    nlinarith

private lemma curved_speed5_barrier (C_g : ℝ) (hC : 0 ≤ C_g) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ (η ρ : ℝ),
      0 ≤ η → η ≤ η₁ → 0 < ρ → ρ ≤ 1 / 2 →
      (2 + C_g * η) / ρ + C_g * η ≤ (11 / 5 : ℝ) / ρ ∧
      (11 / 5 : ℝ) / ρ < (12 / 5 : ℝ) / ρ ∧
      (12 / 5 : ℝ) / ρ ≤ (1 - C_g * η) * (5 / (2 * ρ)) := by
  refine ⟨1 / (25 * (C_g + 1)), by positivity, ?_⟩
  intro η ρ hη hη1 hρ hρ2
  have hCgη : C_g * η ≤ 1 / 25 := by
    have hpos : 0 < C_g + 1 := by linarith
    have h1 : C_g * η ≤ C_g * (1 / (25 * (C_g + 1))) := by
      exact mul_le_mul_of_nonneg_left hη1 hC
    have h2 : C_g / (25 * (C_g + 1)) ≤ 1 / 25 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [show C_g * (1 / (25 * (C_g + 1))) = C_g / (25 * (C_g + 1)) by ring]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : C_g * η * ρ ≤ (1 / 50 : ℝ) := by nlinarith
    have h2 : (2 + C_g * η) + C_g * η * ρ ≤ 11 / 5 := by linarith
    have h3 : ((2 + C_g * η) + C_g * η * ρ) / ρ ≤ (11 / 5 : ℝ) / ρ :=
      div_le_div_of_nonneg_right h2 (le_of_lt hρ)
    have heq : ((2 + C_g * η) + C_g * η * ρ) / ρ = (2 + C_g * η) / ρ + C_g * η := by
      field_simp
    linarith
  · exact div_lt_div_of_pos_right (by norm_num) hρ
  · have h1 : (12 / 5 : ℝ) ≤ (1 - C_g * η) * (5 / 2) := by linarith
    have h2 : (12 / 5 : ℝ) / ρ ≤ ((1 - C_g * η) * (5 / 2)) / ρ :=
      div_le_div_of_nonneg_right h1 (le_of_lt hρ)
    have heq : ((1 - C_g * η) * (5 / 2)) / ρ = (1 - C_g * η) * (5 / (2 * ρ)) := by
      field_simp
    linarith

private lemma sphere_confinement
    (f₀ : Vec3 → ℝ) (p : Vec3) (ε t : ℝ)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) (ht : 0 < t)
    (hLip : ∀ w' : Vec3, |f₀ w' - f₀ p| ≤ ε * Real.sqrt (horizNormSq w' p))
    (hAvoid : ∀ (c : Vec3) (ρ : ℝ), 0 < ρ → 5 * t < ρ ^ 2 →
      (∀ w' : Vec3, ρ ^ 2 < horizNormSq w' c + (f₀ w' - c 2) ^ 2) →
      ρ ^ 2 - 5 * t ≤ horizNormSq p c + (p 2 - c 2) ^ 2) :
    |p 2 - f₀ p| ≤ Real.sqrt (5 * (1 + ε ^ 2) * t) ∧
      ∀ K : ℝ, 4 ≤ K → K * Real.sqrt t ≤ 1 / 4 →
        |p 2 - f₀ p| ≤ (2 * K * ε + 5 / K) * Real.sqrt t := by
  have hmacro : |p 2 - f₀ p| ≤ Real.sqrt (5 * (1 + ε ^ 2) * t) := by
    by_contra hgt
    push Not at hgt
    set a : ℝ := |p 2 - f₀ p|
    have hsq_gt : 5 * (1 + ε ^ 2) * t < a ^ 2 := by
      have ha_nn : 0 ≤ a := abs_nonneg _
      have h1 : Real.sqrt (5 * (1 + ε ^ 2) * t) ^ 2 < a ^ 2 := by nlinarith [Real.sqrt_nonneg (5 * (1 + ε ^ 2) * t)]
      rwa [Real.sq_sqrt (by positivity)] at h1
    have h1eps : 0 < 1 + ε ^ 2 := by positivity
    have h5t_lt : 5 * t < a ^ 2 / (1 + ε ^ 2) := by
      rw [lt_div_iff₀ h1eps]; linarith
    set ρsq : ℝ := (5 * t + a ^ 2 / (1 + ε ^ 2)) / 2
    have hρsq_pos : 0 < ρsq := by dsimp only [ρsq]; linarith
    have h5t_lt_ρsq : 5 * t < ρsq := by dsimp only [ρsq]; linarith
    have hρsq_lt : ρsq < a ^ 2 / (1 + ε ^ 2) := by dsimp only [ρsq]; linarith
    set ρ : ℝ := Real.sqrt ρsq
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρsq_pos
    have hρ_sq : ρ ^ 2 = ρsq := Real.sq_sqrt (le_of_lt hρsq_pos)
    have hdisj : ∀ w' : Vec3, ρ ^ 2 < horizNormSq w' p + (f₀ w' - p 2) ^ 2 := by
      intro w'
      have hH_nn : 0 ≤ horizNormSq w' p := by unfold horizNormSq; positivity
      set dH : ℝ := Real.sqrt (horizNormSq w' p)
      have hdH_sq : dH ^ 2 = horizNormSq w' p := Real.sq_sqrt hH_nn
      have hLw : |f₀ w' - f₀ p| ≤ ε * dH := hLip w'
      have htri : a - ε * dH ≤ |f₀ w' - p 2| := by
        have htr : |p 2 - f₀ p| ≤ |p 2 - f₀ w'| + |f₀ w' - f₀ p| := abs_sub_le _ _ _
        have hsym : |p 2 - f₀ w'| = |f₀ w' - p 2| := abs_sub_comm _ _
        linarith
      have hcs : a ^ 2 / (1 + ε ^ 2) ≤ dH ^ 2 + (f₀ w' - p 2) ^ 2 := by
        rw [div_le_iff₀ h1eps]
        have hsq_ge : (a - ε * dH) ^ 2 ≤ (f₀ w' - p 2) ^ 2 ∨ a ≤ ε * dH := by
          by_cases hle : a ≤ ε * dH
          · exact Or.inr hle
          · push Not at hle
            left
            have h1 : (a - ε * dH) ^ 2 ≤ |f₀ w' - p 2| ^ 2 := by nlinarith [abs_nonneg (f₀ w' - p 2)]
            rwa [sq_abs] at h1
        rcases hsq_ge with h1 | h2
        · have hident : (dH ^ 2 + (a - ε * dH) ^ 2) * (1 + ε ^ 2) - a ^ 2 =
              ((1 + ε ^ 2) * dH - ε * a) ^ 2 := by ring
          nlinarith [sq_nonneg ((1 + ε ^ 2) * dH - ε * a)]
        · have ha2 : a ^ 2 ≤ ε ^ 2 * dH ^ 2 := by nlinarith [abs_nonneg (p 2 - f₀ p), Real.sqrt_nonneg (horizNormSq w' p)]
          nlinarith [sq_nonneg (f₀ w' - p 2)]
      rw [hρ_sq, ← hdH_sq]
      linarith
    have hav := hAvoid p ρ hρ_pos (by rw [hρ_sq]; exact h5t_lt_ρsq) hdisj
    have hzero : horizNormSq p p + (p 2 - p 2) ^ 2 = 0 := by unfold horizNormSq; ring
    rw [hρ_sq, hzero] at hav
    linarith
  refine ⟨hmacro, ?_⟩
  intro K hK hKt
  set R₀ : ℝ := K * Real.sqrt t
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hR₀_pos : 0 < R₀ := by positivity
  have hK2 : 16 ≤ K ^ 2 := by nlinarith
  have h5t_lt_R₀sq : 5 * t < R₀ ^ 2 := by
    have h1 : R₀ ^ 2 = K ^ 2 * t := by dsimp only [R₀]; rw [mul_pow, Real.sq_sqrt (le_of_lt ht)]
    rw [h1]; nlinarith
  have hmacro_le_R₀ : |p 2 - f₀ p| ≤ R₀ := by
    have h1 : 5 * (1 + ε ^ 2) * t ≤ R₀ ^ 2 := by
      have hsq : R₀ ^ 2 = K ^ 2 * t := by dsimp only [R₀]; rw [mul_pow, Real.sq_sqrt (le_of_lt ht)]
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      rw [hsq]; nlinarith
    calc |p 2 - f₀ p| ≤ Real.sqrt (5 * (1 + ε ^ 2) * t) := hmacro
      _ ≤ Real.sqrt (R₀ ^ 2) := Real.sqrt_le_sqrt h1
      _ = R₀ := Real.sqrt_sq (le_of_lt hR₀_pos)
  have hball_step : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * (p 2 - f₀ p) ≤ (2 * K * ε + 5 / K) * Real.sqrt t := by
    intro s hs
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    set c : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (fun i => if i = 2 then f₀ p + s * (R₀ + 2 * K * ε * Real.sqrt t) else p i)
    have hc0 : c 0 = p 0 := by simp [c]
    have hc1 : c 1 = p 1 := by simp [c]
    have hc2 : c 2 = f₀ p + s * (R₀ + 2 * K * ε * Real.sqrt t) := by simp [c]
    have hH_eq : ∀ w' : Vec3, horizNormSq w' c = horizNormSq w' p := by
      intro w'; unfold horizNormSq; rw [hc0, hc1]
    have hdisj : ∀ w' : Vec3, R₀ ^ 2 < horizNormSq w' c + (f₀ w' - c 2) ^ 2 := by
      intro w'
      rw [hH_eq w']
      by_cases hH : R₀ ^ 2 < horizNormSq w' p
      · nlinarith [sq_nonneg (f₀ w' - c 2)]
      · push Not at hH
        have hdH : Real.sqrt (horizNormSq w' p) ≤ R₀ := by
          calc Real.sqrt (horizNormSq w' p) ≤ Real.sqrt (R₀ ^ 2) := Real.sqrt_le_sqrt hH
            _ = R₀ := Real.sqrt_sq (le_of_lt hR₀_pos)
        have hLw : |f₀ w' - f₀ p| ≤ ε * R₀ :=
          le_trans (hLip w') (mul_le_mul_of_nonneg_left hdH (le_of_lt hε))
        have hshift : R₀ + K * ε * Real.sqrt t ≤ |f₀ w' - c 2| := by
          rw [hc2]
          have h1 : |f₀ w' - (f₀ p + s * (R₀ + 2 * K * ε * Real.sqrt t))| =
              |s * (R₀ + 2 * K * ε * Real.sqrt t) - (f₀ w' - f₀ p)| := by
            rw [abs_sub_comm]; congr 1; ring
          rw [h1]
          have h2 : |s * (R₀ + 2 * K * ε * Real.sqrt t)| - |f₀ w' - f₀ p| ≤
              |s * (R₀ + 2 * K * ε * Real.sqrt t) - (f₀ w' - f₀ p)| := abs_sub_abs_le_abs_sub _ _
          have h3 : |s * (R₀ + 2 * K * ε * Real.sqrt t)| = R₀ + 2 * K * ε * Real.sqrt t := by
            rw [abs_mul]
            have habss : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
            rw [habss, one_mul, abs_of_pos (by positivity)]
          have hεR : ε * R₀ = K * ε * Real.sqrt t := by ring
          linarith
        have hpos_extra : 0 < K * ε * Real.sqrt t := by positivity
        have hsq : R₀ ^ 2 < (f₀ w' - c 2) ^ 2 := by
          have h1 : R₀ ^ 2 < |f₀ w' - c 2| ^ 2 := by nlinarith
          rwa [sq_abs] at h1
        have hH_nn : 0 ≤ horizNormSq w' p := by unfold horizNormSq; positivity
        linarith
    have hav := hAvoid c R₀ hR₀_pos h5t_lt_R₀sq hdisj
    have hHp : horizNormSq p c = 0 := by rw [hH_eq p]; unfold horizNormSq; ring
    rw [hHp, zero_add, hc2] at hav
    have hdiff_sq : (p 2 - (f₀ p + s * (R₀ + 2 * K * ε * Real.sqrt t))) ^ 2 =
        (R₀ + 2 * K * ε * Real.sqrt t - s * (p 2 - f₀ p)) ^ 2 := by
      have h1 : p 2 - (f₀ p + s * (R₀ + 2 * K * ε * Real.sqrt t)) =
          -s * (R₀ + 2 * K * ε * Real.sqrt t - s * (p 2 - f₀ p)) := by
        calc p 2 - (f₀ p + s * (R₀ + 2 * K * ε * Real.sqrt t))
            = s ^ 2 * (p 2 - f₀ p) - s * (R₀ + 2 * K * ε * Real.sqrt t) := by rw [hs2, one_mul]; ring
          _ = -s * (R₀ + 2 * K * ε * Real.sqrt t - s * (p 2 - f₀ p)) := by ring
      rw [h1, mul_pow, neg_sq, hs2, one_mul]
    rw [hdiff_sq] at hav
    have hgap_nn : 0 ≤ R₀ + 2 * K * ε * Real.sqrt t - s * (p 2 - f₀ p) := by
      have h1 : s * (p 2 - f₀ p) ≤ |p 2 - f₀ p| := by
        rcases hs with rfl | rfl
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      linarith [show 0 ≤ 2 * K * ε * Real.sqrt t by positivity]
    by_contra hbad
    push Not at hbad
    have hsmall : R₀ + 2 * K * ε * Real.sqrt t - s * (p 2 - f₀ p) < R₀ - (5 / K) * Real.sqrt t := by
      linarith
    have hRminus_pos : 0 < R₀ - (5 / K) * Real.sqrt t := by
      have h1 : (5 / K) * Real.sqrt t < R₀ := by
        have hKpos : 0 < K := by linarith
        have h5Klt : 5 / K < K := by rw [div_lt_iff₀ hKpos]; linarith
        exact mul_lt_mul_of_pos_right h5Klt hst_pos
      linarith
    have hsq_lt : (R₀ + 2 * K * ε * Real.sqrt t - s * (p 2 - f₀ p)) ^ 2 <
        (R₀ - (5 / K) * Real.sqrt t) ^ 2 := by
      have ha_nn : 0 ≤ R₀ + 2 * K * ε * Real.sqrt t - s * (p 2 - f₀ p) := hgap_nn
      exact by simpa [sq] using mul_self_lt_mul_self ha_nn hsmall
    have hsq_le_rad : (R₀ - (5 / K) * Real.sqrt t) ^ 2 < R₀ ^ 2 - 5 * t := by
      have hKpos : 0 < K := by linarith
      have hRsq : R₀ * ((5 / K) * Real.sqrt t) = 5 * t := by
        have hmul : R₀ * ((5 / K) * Real.sqrt t) = (K * (5 / K)) * (Real.sqrt t * Real.sqrt t) := by
          dsimp only [R₀]; ring
        rw [hmul, mul_div_cancel₀ _ (ne_of_gt hKpos), Real.mul_self_sqrt (le_of_lt ht)]
      have hsq5 : ((5 / K) * Real.sqrt t) ^ 2 = (25 / K ^ 2) * t := by
        rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt ht)]; ring
      have h25 : 25 / K ^ 2 < 5 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have h25t : (25 / K ^ 2) * t < 5 * t := mul_lt_mul_of_pos_right h25 ht
      have hexp : (R₀ - (5 / K) * Real.sqrt t) ^ 2 =
          R₀ ^ 2 - 2 * (R₀ * ((5 / K) * Real.sqrt t)) + ((5 / K) * Real.sqrt t) ^ 2 := by ring
      linarith
    linarith
  rw [abs_le]
  constructor
  · have hneg := hball_step (-1) (Or.inr rfl)
    linarith
  · have hpos := hball_step 1 (Or.inl rfl)
    linarith

private lemma height_o_sqrt_t (υ : ℝ) (hυ : 0 < υ) (hυ4 : υ < 1 / 4) :
    ∃ ε₁ δ₁ : ℝ, 0 < ε₁ ∧ 0 < δ₁ ∧
      ∀ (ε δ t f₀w z₃ : ℝ), 0 < ε → ε ≤ ε₁ → 0 < δ → δ ≤ δ₁ →
        0 < t → t ≤ δ ^ 2 → |f₀w| ≤ ε * δ →
        (∀ K : ℝ, 4 ≤ K → K ≤ 1 / (4 * Real.sqrt t) →
          |z₃ - f₀w| ≤ (2 * K * ε + 5 / K) * Real.sqrt t) →
        |z₃| < υ * δ := by
  refine ⟨min (1 / 16) ((υ / 32) ^ 2), min (1 / 16) (υ / 64), by positivity, by positivity, ?_⟩
  intro ε δ t f₀w z₃ hε hε1 hδ hδ1 ht htδ hf₀ htan
  have hε16 : ε ≤ 1 / 16 := le_trans hε1 (min_le_left _ _)
  have hεv : ε ≤ (υ / 32) ^ 2 := le_trans hε1 (min_le_right _ _)
  have hδ16 : δ ≤ 1 / 16 := le_trans hδ1 (min_le_left _ _)
  have hδv : δ ≤ υ / 64 := le_trans hδ1 (min_le_right _ _)
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hst_le_δ : Real.sqrt t ≤ δ := by
    calc Real.sqrt t ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt htδ
      _ = δ := Real.sqrt_sq (le_of_lt hδ)
  have hsε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsε_le : Real.sqrt ε ≤ υ / 32 := by
    calc Real.sqrt ε ≤ Real.sqrt ((υ / 32) ^ 2) := Real.sqrt_le_sqrt hεv
      _ = υ / 32 := Real.sqrt_sq (by positivity)
  have hsε_le4 : Real.sqrt ε ≤ 1 / 4 := by
    calc Real.sqrt ε ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  set K : ℝ := min ((Real.sqrt ε)⁻¹) (1 / (4 * δ))
  have hK4 : 4 ≤ K := by
    apply le_min
    · rw [le_inv_comm₀ (by norm_num) hsε_pos]; linarith
    · rw [le_div_iff₀ (by positivity)]; linarith
  have hK_le : K ≤ 1 / (4 * Real.sqrt t) := by
    calc K ≤ 1 / (4 * δ) := min_le_right _ _
      _ ≤ 1 / (4 * Real.sqrt t) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have htanK := htan K hK4 hK_le
  have h2Kε : 2 * K * ε ≤ 2 * Real.sqrt ε := by
    have h1 : K ≤ (Real.sqrt ε)⁻¹ := min_le_left _ _
    have h2 : K * ε ≤ (Real.sqrt ε)⁻¹ * ε := mul_le_mul_of_nonneg_right h1 (le_of_lt hε)
    have h3 : (Real.sqrt ε)⁻¹ * ε = Real.sqrt ε := by
      calc (Real.sqrt ε)⁻¹ * ε
          = (Real.sqrt ε)⁻¹ * (Real.sqrt ε * Real.sqrt ε) := by rw [Real.mul_self_sqrt (le_of_lt hε)]
        _ = (Real.sqrt ε)⁻¹ * Real.sqrt ε * Real.sqrt ε := by rw [mul_assoc]
        _ = Real.sqrt ε := by rw [inv_mul_cancel₀ (ne_of_gt hsε_pos), one_mul]
    linarith
  have h5K : 5 / K ≤ 5 * Real.sqrt ε + 20 * δ := by
    rcases le_total ((Real.sqrt ε)⁻¹) (1 / (4 * δ)) with hle | hge
    · have hKeq : K = (Real.sqrt ε)⁻¹ := min_eq_left hle
      rw [hKeq, div_inv_eq_mul]; linarith
    · have hKeq : K = 1 / (4 * δ) := min_eq_right hge
      rw [hKeq, div_div_eq_mul_div, div_one]; linarith
  have hcomb : (2 * K * ε + 5 / K) * Real.sqrt t ≤ (7 * Real.sqrt ε + 20 * δ) * δ := by
    have h1 : 2 * K * ε + 5 / K ≤ 7 * Real.sqrt ε + 20 * δ := by linarith
    calc (2 * K * ε + 5 / K) * Real.sqrt t
        ≤ (7 * Real.sqrt ε + 20 * δ) * Real.sqrt t := mul_le_mul_of_nonneg_right h1 (le_of_lt hst_pos)
      _ ≤ (7 * Real.sqrt ε + 20 * δ) * δ := mul_le_mul_of_nonneg_left hst_le_δ (by positivity)
  have htri : |z₃| ≤ |f₀w| + |z₃ - f₀w| := by
    have h1 : z₃ = f₀w + (z₃ - f₀w) := by ring
    conv_lhs => rw [h1]
    exact abs_add_le _ _
  have hε_le_sε : ε ≤ Real.sqrt ε := by
    have : ε ≤ (1 / 4) * Real.sqrt ε := by
      have h1 : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt (le_of_lt hε)).symm
      nlinarith
    linarith
  have hsum_lt : ε + 7 * Real.sqrt ε + 20 * δ < υ := by linarith
  have hfin : |z₃| ≤ (ε + 7 * Real.sqrt ε + 20 * δ) * δ := by linarith
  have hlt : (ε + 7 * Real.sqrt ε + 20 * δ) * δ < υ * δ :=
    mul_lt_mul_of_pos_right hsum_lt hδ
  linarith

/-- Proved Engine 2: Theorem 1.1 density-gap rigidity, point-picking, and barrier confinement. -/
theorem thm_1_1_density_gap_point_picking_and_barriers_proved :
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
  ⟨density_gap_rigidity, point_picking_bound, curved_speed5_barrier, sphere_confinement, height_o_sqrt_t⟩

end MCFAllTimesUniqueness
