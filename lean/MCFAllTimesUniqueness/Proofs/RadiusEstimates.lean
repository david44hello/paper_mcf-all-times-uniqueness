-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MCFAllTimesUniqueness.Proofs.DelayedLyapunov
public import MCFAllTimesUniqueness.Defs.Core

@[expose] public section

open Real Finset

namespace MCFAllTimesUniqueness.Radii

open MCFAllTimesUniqueness.Delayed

noncomputable def weight (R : ℝ) := Real.exp (-(R^2)/8)

lemma weight_pos (R : ℝ) : 0 < weight R := Real.exp_pos _

lemma weight_lt {R : ℝ} (hr : 0 < R) : weight R < 1 := by
  apply Real.exp_lt_one_iff.mpr
  linarith [sq_pos_of_pos hr]

lemma weight_min {R T : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T) :
    weight (min R T) = max (weight R) (weight T) := by
  rcases le_total R T with h | h
  · rw [min_eq_left h, max_eq_left]
    exact Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ hr h 2])
  · rw [min_eq_right h, max_eq_right]
    exact Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ ht h 2])

lemma weight_pow (R α : ℝ) : weight R ^ α = Real.exp (-α * R^2 / 8) := by
  unfold weight
  rw [← Real.exp_mul]
  congr 1; ring

lemma weight_scale (Q R : ℝ) : weight (Q*R) = weight R ^ (Q^2 : ℝ) := by
  rw [weight_pow]
  unfold weight
  congr 1; ring

lemma weight_raw {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) : weight (rawSliceRadius a) = a := by
  have hg : 0 ≤ Real.log (1/a) := Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  unfold weight rawSliceRadius
  rw [Real.sq_sqrt (by positivity), one_div, Real.log_inv,
    show -(8 * -Real.log a) / 8 = Real.log a by ring, Real.exp_log ha]

lemma weight_step {a R : ℝ} (ha : a ≤ 1) (hr : 0 ≤ R) :
    weight (if 0 < a then min R (rawSliceRadius a) else R) = max a (weight R) := by
  split_ifs with h
  · rw [weight_min hr (show 0 ≤ rawSliceRadius a from Real.sqrt_nonneg _), weight_raw h ha, max_comm]
  · exact (max_eq_right ((le_of_not_gt h).trans (weight_pos _).le)).symm

lemma weight_cap {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    weight (curvedMaxRadius t j) = Real.exp (-(t+j)/2) := by
  unfold weight curvedMaxRadius
  rw [Real.sq_sqrt (by positivity)]
  congr 1; ring

lemma amp_sq {E : ℕ → ℝ} (hm : Antitone E) (j : ℕ) :
    E j - E (j+1) = (stepAmplitude E j)^2 :=
  (Real.sq_sqrt (sub_nonneg.mpr (hm (Nat.le_succ j)))).symm

lemma amp_bound {E : ℕ → ℝ} (hE : ∀ i, 0 ≤ E i) (hm : Antitone E) (j : ℕ) :
    stepAmplitude E j ≤ Real.sqrt (E 0) :=
  Real.sqrt_le_sqrt ((sub_le_self _ (hE _)).trans (hm (Nat.zero_le _)))

lemma radius_nonneg {a : ℕ → ℝ} {Q R : ℝ} (hq : 0 ≤ Q) (hr : 0 ≤ R) (j : ℕ) :
    0 ≤ delayedRadius Q R a j := by
  induction j with
  | zero =>
    rw [delayedRadius]; split
    · exact le_min hr (Real.sqrt_nonneg _)
    · exact hr
  | succ j ih =>
    rw [delayedRadius]; split
    · exact le_min (mul_nonneg hq ih) (Real.sqrt_nonneg _)
    · exact mul_nonneg hq ih

lemma cap_nonneg {a : ℕ → ℝ} {Q R t : ℝ} (hq : 0 ≤ Q) (hr : 0 ≤ R) (j : ℕ) :
    0 ≤ cappedDelayedRadius Q R t a j := by
  have hc (i : ℕ) : 0 ≤ curvedMaxRadius t i := Real.sqrt_nonneg _
  induction j with
  | zero =>
    rw [cappedDelayedRadius]; split
    · exact le_min (le_min hr (hc 0)) (Real.sqrt_nonneg _)
    · exact le_min hr (hc 0)
  | succ j ih =>
    rw [cappedDelayedRadius]; split
    · exact le_min (le_min (mul_nonneg hq ih) (hc _)) (Real.sqrt_nonneg _)
    · exact le_min (mul_nonneg hq ih) (hc _)

/-- In Gaussian variables, a zero amplitude simply drops out of the maximum. -/
lemma flat_rec {a : ℕ → ℝ} {Q R : ℝ} (hq : 0 ≤ Q) (hr : 0 ≤ R) (ha : ∀ i, a i ≤ 1) :
    let z := fun j => weight (delayedRadius Q R a j)
    z 0 = max (a 0) (weight R) ∧
    ∀ j, z (j+1) = max (a (j+1)) (z j ^ (Q^2 : ℝ)) := by
  dsimp only
  constructor
  · rw [delayedRadius, weight_step (ha _) hr]
  · intro j
    rw [delayedRadius]
    rw [weight_step (ha _) (mul_nonneg hq (radius_nonneg hq hr _)), weight_scale]

lemma curved_rec {a : ℕ → ℝ} {Q R t : ℝ} (hq : 0 ≤ Q) (hr : 0 ≤ R) (ht : 0 ≤ t)
    (ha : ∀ i, a i ≤ 1) :
    let z := fun j => weight (cappedDelayedRadius Q R t a j)
    z 0 = max (a 0) (max (weight R) (Real.exp (-t/2))) ∧
    ∀ j : ℕ, z (j+1) = max (a (j+1)) (max (z j ^ (Q^2 : ℝ)) (Real.exp (-(t+↑(j+1))/2))) := by
  have hc (i : ℕ) : 0 ≤ curvedMaxRadius t i := Real.sqrt_nonneg _
  dsimp only
  constructor
  · rw [cappedDelayedRadius]
    rw [weight_step (ha _) (le_min hr (hc _)), weight_min hr (hc _), weight_cap ht]
    simp
  · intro j
    rw [cappedDelayedRadius]
    have hb := mul_nonneg hq (cap_nonneg (t := t) (a := a) hq hr j)
    rw [weight_step (ha _) (le_min hb (hc _)), weight_min hb (hc _), weight_cap ht, weight_scale]

lemma calibration {θ η c : ℝ} (he : 0 < η) (hec : η < c)
    (hct : c < θ) (ht : θ < 1 / 2) :
    0 < pExp θ c ∧ pExp θ c < θ ∧ η * (1-pExp θ c) ≤ θ-pExp θ c ∧
      (1-η)*((1-pExp θ c)/(1-θ)) = kappaExp η c := by
  have hc : 0 < 1-c := by linarith
  have ht' : 0 < 1-θ := by linarith
  have h₁ : 1 - pExp θ c = (1-θ)/(1-c) := by unfold pExp; field_simp; ring
  have h₂ : θ - pExp θ c = c * (1-pExp θ c) := by rw [h₁]; unfold pExp; field_simp; ring
  refine ⟨div_pos (by linarith) hc, ?_, ?_, ?_⟩
  · apply sub_pos.mp
    rw [h₂, h₁]
    exact mul_pos (by linarith) (by positivity)
  · rw [h₂, h₁]
    gcongr
  · rw [h₁]; unfold kappaExp; field_simp

lemma aperture {R : ℕ → ℝ} {M δ β : ℝ}
    (hR : ∀ n, 0 ≤ R n) (hM : 0 < M) (hβ : 1 ≤ β)
    (hδ : 0 < δ) (hδ' : δ < 1) (hu : ∀ n, weight (R n) ≤ δ)
    (hb : ∀ n : ℕ, 1 ≤ n → weight (R n) ^ 2 ≤ M * (n : ℝ) ^ (-β)) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n → 2*b*√(Real.log (n+2 : ℝ)) ≤ R n := by
  let d := -8 * Real.log δ
  let A := 1 + |Real.log (3*M)| / d
  have hd : 0 < d := mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg hδ hδ')
  have hA : 0 < A := by unfold A; positivity
  refine ⟨1/(2 * √A), by positivity, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmin : d ≤ (R n)^2 := by
    have hu' := Real.log_le_log (weight_pos _) (hu n)
    rw [weight, Real.log_exp] at hu'
    unfold d; linarith
  have hlog : Real.log (n+2 : ℝ) ≤ A * (R n)^2 := by
    have hnz : (↑n + 2 : ℝ) * weight (R n)^2 ≤ 3 * M := by
      calc
        _ ≤ (3 * n) * (M * (n : ℝ) ^ (-β)) :=
          mul_le_mul (by linarith) (hb n hn) (sq_nonneg _) (by positivity)
        _ ≤ (3 * n) * (M * (n : ℝ) ^ (-(1 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn'
            (neg_le_neg hβ)) hM.le
        _ = _ := by rw [Real.rpow_neg_one]; field_simp
    have h := Real.log_le_log (by have := weight_pos (R n); positivity) hnz
    rw [Real.log_mul (by positivity) (by have := weight_pos (R n); positivity),
      Real.log_pow, weight, Real.log_exp] at h
    have hl := mul_le_mul_of_nonneg_left hmin
      (show 0 ≤ |Real.log (3*M)| / d by positivity)
    rw [div_mul_cancel₀ _ hd.ne'] at hl
    unfold A; push_cast at h
    nlinarith [le_abs_self (Real.log (3*M)), sq_nonneg (R n)]
  have hs := Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_mul hA.le, Real.sqrt_sq (hR _)] at hs
  field_simp
  linarith

/-- Flat and curved schedules differ only by a geometrically decreasing cap in
the Gaussian variable. -/
theorem rates {E R b : ℕ → ℝ} {θ η c Q R₀ C : ℝ}
    (hE : ∀ j, 0 ≤ E j) (hm : Antitone E) (hsmall : E 0 < 1)
    (he : 0 < η) (hec : η < c) (hct : c < θ) (ht : θ < 1/2)
    (hq : 1 < Q) (hr : 0 < R₀) (hC : 0 < C)
    (hb : ∀ j, 0 ≤ b j) (hb0 : b 0 < 1) (hbdec : ∀ j, b (j+1) ≤ Real.exp (-1/2) * b j)
    (hR : ∀ j, 0 ≤ R j)
    (h₀ : weight (R 0) = max (stepAmplitude E 0) (max (weight R₀) (b 0)))
    (hrec : ∀ j, weight (R (j+1)) =
      max (stepAmplitude E (j+1)) (max (weight (R j) ^ (Q^2 : ℝ)) (b (j+1))))
    (hls : ∀ j, E (j+1) ^ (1-θ) ≤ C * (stepAmplitude E j +
      Real.exp (-(1-η)*(R j)^2/8) + (b j ^ 2) ^ (1-θ))) :
    Summable (stepAmplitude E) ∧
    ∃ C_E K c₀ : ℝ, 0 < C_E ∧ 0 < K ∧ 0 < c₀ ∧
      (∀ n : ℕ, 1 ≤ n → E n ≤ C_E * (n : ℝ) ^ (-betaExp (pExp θ c))) ∧
      (∀ m : ℕ, 1 ≤ m → ∑' j : ℕ, stepAmplitude E (m+j) ≤ K * (m : ℝ) ^ (-gammaRateExp (pExp θ c))) ∧
      (∀ j : ℕ, 1 ≤ j → 2 * c₀ * √(Real.log (j+2 : ℝ)) ≤ R j) := by
  let z := fun j => weight (R j)
  let δ := max (Real.sqrt (E 0)) (max (weight R₀) (b 0))
  have hδ : 0 < δ := lt_of_lt_of_le (weight_pos _) ((le_max_left _ _).trans (le_max_right _ _))
  have hδ' : δ < 1 := max_lt (by nlinarith [Real.sq_sqrt (hE 0)]) (max_lt (weight_lt hr) hb0)
  have hq' : 1 < (Q^2 : ℝ) := by nlinarith
  have hr' : Real.exp (-1/2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdom (j : ℕ) : stepAmplitude E j ≤ z j ∧ b j ≤ z j := by
    unfold z
    cases j with
    | zero => rw [h₀]; exact ⟨le_max_left _ _, (le_max_right _ _).trans (le_max_right _ _)⟩
    | succ j => rw [hrec]; exact ⟨le_max_left _ _, (le_max_right _ _).trans (le_max_right _ _)⟩
  have hcap (j : ℕ) : b (j+1) ≤ Real.exp (-1/2) * z j :=
    (hbdec j).trans (mul_le_mul_of_nonneg_left (hdom j).2 (Real.exp_pos _).le)
  have hbound (j : ℕ) : z j ≤ δ := by
    induction j with
    | zero => unfold z; rw [h₀]; exact max_le_max (amp_bound hE hm _) le_rfl
    | succ j ih =>
      unfold z; rw [hrec]
      apply max_le ((amp_bound hE hm _).trans (le_max_left _ _))
      exact max_le ((Real.rpow_le_self_of_le_one (weight_pos _).le (ih.trans hδ'.le) hq'.le).trans ih)
        ((hcap j).trans ((mul_le_of_le_one_left (weight_pos _).le hr'.le).trans ih))
  obtain ⟨hp, hpt, hslack, _⟩ := calibration he hec hct ht
  have haux := gaussian_rates (w := fun j => b j ^ 2) hp hpt ht he.le hslack hC hq'
    hδ hδ' (Real.exp_pos _).le hr' hE (fun j => show 0 ≤ stepAmplitude E j from Real.sqrt_nonneg _)
    (fun j => (hdom j).1) hbound (fun j => sq_nonneg _) (fun j =>
      pow_le_pow_left₀ (hb j) (hdom j).2 2) (amp_sq hm)
    (fun j => (hrec j).le.trans (max_le_max le_rfl (max_le_max le_rfl (hcap j))))
    (fun j => by unfold z; rw [weight_pow]; exact hls j)
  obtain ⟨hsum, _, M, hM, hest⟩ := haux
  have hβ : 1 ≤ betaExp (pExp θ c) := by
    unfold betaExp
    rw [le_div_iff₀ (by linarith : 0 < 1-2*pExp θ c)]
    linarith
  obtain ⟨c₀, hc₀, hgrow⟩ := aperture hR hM hβ hδ hδ' hbound (fun n hn => (hest n hn).2.1)
  exact ⟨hsum, M, M, c₀, hM, hM, hc₀, fun n hn => (hest n hn).1,
    fun n hn => (hest n hn).2.2, hgrow⟩

lemma amp_le_one {E : ℕ → ℝ} (hE : ∀ j, 0 ≤ E j) (hm : Antitone E) (hs : E 0 < 1)
    (j : ℕ) : stepAmplitude E j ≤ 1 :=
  (amp_bound hE hm j).trans (Real.sqrt_le_one.mpr hs.le)

noncomputable def capTerm (t : ℝ) (j : ℕ) := Real.exp (-(t+j)/2)

lemma cap_term_pow (t θ : ℝ) (j : ℕ) :
    ((capTerm t j)^2) ^ (1-θ) = Real.exp (-(1-θ)*(t+j)) := by
  unfold capTerm
  rw [sq, ← Real.exp_add, ← Real.exp_mul]
  congr 1; ring

lemma cap_term_start (t : ℝ) : capTerm t 0 = Real.exp (-t/2) := by simp [capTerm]

lemma cap_term_step (t : ℝ) (j : ℕ) :
    capTerm t (j+1) = Real.exp (-1/2) * capTerm t j := by
  unfold capTerm
  rw [← Real.exp_add]; congr 1; push_cast; ring

theorem flat_rates : ∀ (E : ℕ → ℝ) (θ η c Q R_in C : ℝ),
      (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in → 0 < C →
      DiscreteLojasiewiczAll E θ η Q R_in C →
      Summable (stepAmplitude E) ∧ ∃ (C_E K c₀ : ℝ), 0 < C_E ∧ 0 < K ∧ 0 < c₀ ∧
        (∀ n : ℕ, 1 ≤ n → E n ≤ C_E * (n : ℝ) ^ (-betaExp (pExp θ c))) ∧
        (∀ m : ℕ, 1 ≤ m →
          ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-gammaRateExp (pExp θ c))) ∧
        (∀ j : ℕ, 1 ≤ j →
          2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
            delayedRadius Q R_in (stepAmplitude E) j) := by
  intro E θ η c Q R C hE hm hs he hec hct ht hq hr hC hls
  have hq0 : 0 ≤ Q := by linarith
  obtain ⟨h₀, hrec⟩ := flat_rec hq0 hr.le (amp_le_one hE hm hs)
  apply rates (b := fun _ => 0) hE hm hs he hec hct ht hq hr hC
    (fun _ => le_rfl) zero_lt_one (fun _ => by simp) (radius_nonneg hq0 hr.le)
  · rw [max_eq_left (weight_pos R).le]; exact h₀
  · intro j
    rw [max_eq_left (Real.rpow_nonneg (weight_pos _).le _)]
    exact hrec j
  · intro j
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), Real.zero_rpow (by linarith : 1-θ ≠ 0), add_zero]
    exact hls j

theorem curved_rates : ∀ (E : ℕ → ℝ) (θ η c Q R_in τ_shift C : ℝ),
      (∀ j, 0 ≤ E j) → Antitone E → E 0 < 1 →
      0 < η → η < c → c < θ → θ < 1 / 2 → 1 < Q → 0 < R_in →
      1 / (Q ^ 2 - 1) ≤ τ_shift → 0 < τ_shift → 0 < C →
      CurvedDiscreteLojasiewiczAll E θ η Q R_in τ_shift C →
      Summable (stepAmplitude E) ∧ ∃ (C_E K c₀ : ℝ), 0 < C_E ∧ 0 < K ∧ 0 < c₀ ∧
        (∀ n : ℕ, 1 ≤ n → E n ≤ C_E * (n : ℝ) ^ (-betaExp (pExp θ c))) ∧
        (∀ m : ℕ, 1 ≤ m →
          ∑' j : ℕ, stepAmplitude E (m + j) ≤ K * (m : ℝ) ^ (-gammaRateExp (pExp θ c))) ∧
        (∀ j : ℕ, 1 ≤ j →
          2 * c₀ * Real.sqrt (Real.log ((j : ℝ) + 2)) ≤
            cappedDelayedRadius Q R_in τ_shift (stepAmplitude E) j) := by
  intro E θ η c Q R t C hE hm hs he hec hct ht hq hr _ ht0 hC hls
  have hq0 : 0 ≤ Q := by linarith
  obtain ⟨h₀, hrec⟩ := curved_rec hq0 hr.le ht0.le (amp_le_one hE hm hs)
  refine rates (b := capTerm t) hE hm hs he hec hct ht hq hr hC
    (fun _ => (Real.exp_pos _).le) ?_ (fun j => (cap_term_step t j).le)
    (cap_nonneg hq0 hr.le) ?_ hrec ?_
  · rw [cap_term_start]; exact Real.exp_lt_one_iff.mpr (by linarith)
  · rw [cap_term_start]; exact h₀
  · intro j
    rw [cap_term_pow]
    exact hls j

end MCFAllTimesUniqueness.Radii
