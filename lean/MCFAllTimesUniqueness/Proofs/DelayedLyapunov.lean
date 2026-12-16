-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open Real Finset

namespace MCFAllTimesUniqueness.Delayed

/-!
The radius enters through its Gaussian weight z. A dissipating energy augmented
by z² accounts for all inherited errors, even when the radius is capped.
-/

lemma power_drop {x y p : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p * (x - y) ≤ (x ^ p - y ^ p) * x ^ (1 - p) := by
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ y / x - 1 by linarith [div_nonneg hy hx.le]) hp hp'
  rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy hx.le] at h
  have hxp := Real.rpow_pos_of_pos hx p
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp at h ⊢
  linarith

lemma inverse_gain {x y s c : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hs : 0 < s) (hs' : s ≤ 1) (hc : 0 < c)
    (hdrop : c * x ^ (1 + s) ≤ x - y) :
    (x ^ s)⁻¹ + s * c ≤ (y ^ s)⁻¹ := by
  have hx := hy.trans_le hyx
  have hxs := Real.rpow_pos_of_pos hx s
  have hys := Real.rpow_pos_of_pos hy s
  have hmain : s * c * (x ^ s * y ^ s) ≤ x ^ s - y ^ s := by
    calc
      _ ≤ s * c * (x ^ s * x ^ s) := by gcongr
      _ ≤ x ^ s - y ^ s := by
        apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hx (1 - s))).mp
        calc
          _ = s * (c * x ^ (1 + s)) := by
            rw [show 1 + s = s + s + (1 - s) by ring, Real.rpow_add hx, Real.rpow_add hx]
            ring
          _ ≤ s * (x - y) := by gcongr
          _ ≤ _ := power_drop hx hy.le hs.le hs'
  field_simp
  linarith

/-- A scalar dissipation inequality yields polynomial decay, including finite extinction. -/
theorem decay {F : ℕ → ℝ} {s c : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hc : 0 < c) (hF : ∀ j, 0 ≤ F j)
    (hdrop : ∀ j, c * F j ^ (1 + s) ≤ F j - F (j + 1))
    (n : ℕ) (hn : 1 ≤ n) :
    F n ≤ (s * c) ^ (-(1 / s)) * (n : ℝ) ^ (-(1 / s)) := by
  have hlin (j : ℕ) (hj : 0 < F j) : s * c * j ≤ (F j ^ s)⁻¹ := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero]; positivity
    | succ k ih =>
      have hle : F (k+1) ≤ F k := sub_nonneg.mp <|
        (mul_nonneg hc.le (Real.rpow_nonneg (hF k) _)).trans (hdrop k)
      rw [Nat.cast_succ, mul_add, mul_one]
      exact (add_le_add_left (ih (hj.trans_le hle)) _).trans
        (inverse_gain hj hle hs hs' hc (hdrop k))
  rcases (hF n).eq_or_lt with hz | hp
  · rw [← hz]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.mul_rpow (by positivity) hn'.le, one_div, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity)]
  calc
    F n = (F n ^ s) ^ s⁻¹ := (Real.rpow_rpow_inv hp.le hs.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      (by simpa using one_div_le_one_div_of_le (by positivity) (hlin n hp)) (by positivity)

lemma length_step {x y z p K D : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : 0 < p) (hp' : p < 1 / 2) (hK : 0 < K) (hD : 0 < D)
    (hd : D * z ^ 2 ≤ x - y) (hls : x ^ (1 - p) ≤ K * z) :
    z ≤ K / (p * D) * (x ^ p - y ^ p) := by
  have hxy : y ≤ x := sub_nonneg.mp ((mul_nonneg hD.le (sq_nonneg z)).trans hd)
  have hpow : 0 ≤ x ^ p - y ^ p := sub_nonneg.mpr (Real.rpow_le_rpow hy hxy hp.le)
  rcases hz.eq_or_lt with h | hz'
  · rw [← h]; positivity
  have hx : 0 < x := by linarith [show 0 < D * z ^ 2 by positivity]
  have hm : p * (D * z ^ 2) ≤ (x ^ p - y ^ p) * (K * z) :=
    (mul_le_mul_of_nonneg_left hd hp.le).trans <| (power_drop hx hy hp.le (by linarith)).trans
      (mul_le_mul_of_nonneg_left hls hpow)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hz').mp
  linarith

/-- A radius inherited from the previous step keeps only a fixed fraction
of the Gaussian weight. A radius determined by the current energy drop
is paid for by that same drop. -/
lemma augmented_drop {u v a z z' ρ : ℝ}
    (hz' : 0 ≤ z')
    (hd : u - v = a ^ 2) (hr : z' ≤ max a (ρ * z)) :
    (1 - ρ ^ 2) * z ^ 2 ≤ (u + z ^ 2) - (v + z' ^ 2) := by
  have hsq : z' ^ 2 ≤ a ^ 2 + (ρ * z) ^ 2 := by
    rcases le_max_iff.mp hr with h | h
    · exact (pow_le_pow_left₀ hz' h 2).trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact (pow_le_pow_left₀ hz' h 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  linarith

lemma augmented_ls {u z K p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hu : 0 ≤ u) (hz : 0 ≤ z) (hz' : z ≤ 1) (hls : u ^ (1-p) ≤ K * z) :
    (u + z ^ 2) ^ (1-p) ≤ (K+1) * z := by
  have hs : (z ^ 2) ^ (1-p) ≤ z := by
    rw [← Real.rpow_natCast_mul hz]
    apply Real.rpow_le_self_of_le_one hz hz'
    norm_num
    linarith
  apply (Real.rpow_add_le_add_rpow hu (sq_nonneg z) (by linarith) (by linarith)).trans
  linarith

lemma scalar_drop {x y z K D p : ℝ} (hx : 0 ≤ x) (hK : 0 < K) (hD : 0 < D)
    (hd : D * z ^ 2 ≤ x - y) (hls : x ^ (1-p) ≤ K * z) :
    D / K ^ 2 * x ^ (1 + (1-2*p)) ≤ x - y := by
  calc
    _ = D / K ^ 2 * (x ^ (1-p)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hx, show 1 + (1-2*p) = (1-p) * (↑(2 : ℕ) : ℝ) by push_cast; ring]
    _ ≤ D / K ^ 2 * (K * z) ^ 2 := by gcongr
    _ = D * z ^ 2 := by field_simp
    _ ≤ _ := hd

lemma length_sum {F a : ℕ → ℝ} {p L : ℝ} (hL : 0 ≤ L) (hF : ∀ j, 0 ≤ F j)
    (n m : ℕ) (hs : ∀ j < m, a (n+j) ≤ L * (F (n+j) ^ p - F (n+(j+1)) ^ p)) :
    ∑ j ∈ range m, a (n+j) ≤ L * F n ^ p := by
  calc
    _ ≤ ∑ j ∈ range m, L * (F (n+j) ^ p - F (n+(j+1)) ^ p) :=
      sum_le_sum fun j hj => hs j (mem_range.mp hj)
    _ = L * (F n ^ p - F (n+m) ^ p) := by
      rw [← mul_sum, sum_range_sub' (fun j => F (n+j) ^ p)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.rpow_nonneg (hF _) _)) hL

/-- The delayed gradient inequality implies summability and both polynomial
rates. No condition on limiting energy or on the number of ancestors is needed. -/
theorem delayed_rates {E a z : ℕ → ℝ} {p K ρ : ℝ}
    (hp : 0 < p) (hp' : p < 1 / 2) (hK : 0 < K)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hE : ∀ j, 0 ≤ E j) (ha : ∀ j, 0 ≤ a j)
    (haz : ∀ j, a j ≤ z j) (hz : ∀ j, z j ≤ 1)
    (hd : ∀ j, E j - E (j+1) = (a j)^2)
    (hr : ∀ j, z (j+1) ≤ max (a (j+1)) (ρ * z j))
    (hls : ∀ j, E (j+1) ^ (1-p) ≤ K * z j) :
    Summable a ∧ Summable z ∧
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n →
      E n ≤ M * (n : ℝ) ^ (-(1 / (1-2*p))) ∧
      (z n)^2 ≤ M * (n : ℝ) ^ (-(1 / (1-2*p))) ∧
      (∑' j : ℕ, a (n+j)) ≤ M * (n : ℝ) ^ (-(p / (1-2*p))) := by
  let F (j : ℕ) := E (j+1) + (z j)^2
  let D := 1 - ρ ^ 2
  let L := (K+1) / (p * D)
  let s := 1 - 2*p
  let c := D / (K+1)^2
  have hD : 0 < D := by unfold D; nlinarith
  have hL : 0 < L := by unfold L; positivity
  have hs : 0 < s := by unfold s; linarith
  have hc : 0 < c := by unfold c; positivity
  have hz0 (j : ℕ) := (ha j).trans (haz j)
  have hF (j : ℕ) : 0 ≤ F j := add_nonneg (hE _) (sq_nonneg _)
  have h₁ (j : ℕ) : D * (z j)^2 ≤ F j - F (j+1) :=
    augmented_drop (hz0 _) (hd (j+1)) (hr j)
  have h₂ (j : ℕ) : F j ^ (1-p) ≤ (K+1) * z j :=
    augmented_ls hp hp' (hE _) (hz0 j) (hz j) (hls j)
  have hlen (n m : ℕ) : ∑ j ∈ range m, z (n+j) ≤ L * F n ^ p := by
    apply length_sum hL.le hF n m
    intro j _
    rw [← Nat.add_assoc]
    exact length_step (hF _) (hz0 _) hp hp' (by positivity) hD (h₁ _) (h₂ _)
  have hsum := summable_of_sum_range_le (fun j => hz0 (0+j)) (hlen 0)
  simp only [zero_add] at hsum
  refine ⟨Summable.of_nonneg_of_le ha haz hsum, hsum, ?_⟩
  let A := (s*c) ^ (-(1 / s))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A + L * A ^ p, by positivity, ?_⟩
  intro n hn
  have hbound : F n ≤ A * (n : ℝ) ^ (-(1 / s)) :=
    decay hs (by unfold s; linarith) hc hF
      (fun j => scalar_drop (hF j) (by positivity) hD (h₁ j) (h₂ j)) n hn
  have hbig : F n ≤ (A + L * A ^ p) * (n : ℝ) ^ (-(1 / s)) :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
  refine ⟨le_trans ?_ hbig, le_trans ?_ hbig, ?_⟩
  · unfold F
    linarith [hd n, pow_le_pow_left₀ (ha n) (haz n) 2]
  · exact le_add_of_nonneg_left (hE _)
  · calc
      _ ≤ L * F n ^ p := by
        apply Real.tsum_le_of_sum_range_le (fun j => ha (n+j))
        intro m
        exact (sum_le_sum (fun j _ => haz (n+j))).trans (hlen n m)
      _ ≤ L * (A * (n : ℝ) ^ (-(1 / s))) ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hF _) hbound hp.le) hL.le
      _ = L * A ^ p * (n : ℝ) ^ (-(p / s)) := by
        rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg n),
          show -(1 / s) * p = -(p / s) by ring, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity)

lemma reduce_ls {E a z w p θ η C : ℝ}
    (hp : 0 < p) (hpt : p < θ) (ht : θ < 1 / 2)
    (hη : 0 ≤ η) (hslack : η * (1-p) ≤ θ-p) (hC : 0 < C)
    (hE : 0 ≤ E) (ha : a ≤ z) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hw : 0 ≤ w) (hwz : w ≤ z^2)
    (hls : E ^ (1-θ) ≤ C * (a + z ^ (1-η) + w ^ (1-θ))) :
    E ^ (1-p) ≤ (3*C) ^ ((1-p)/(1-θ)) * z ^ ((1-η)*((1-p)/(1-θ))) := by
  have ht' : 0 < 1-θ := by linarith
  have hp' : 0 < 1-p := by linarith
  have hη' : 0 < 1-η := by nlinarith
  have h₁ := ha.trans (Real.self_le_rpow_of_le_one hz hz' (show 1-η ≤ 1 by linarith))
  have h₂ : w ^ (1-θ) ≤ z ^ (1-η) := by
    apply (Real.rpow_le_rpow hw hwz ht'.le).trans
    rw [← Real.rpow_natCast_mul hz]
    apply Real.rpow_le_rpow_of_exponent_ge' hz hz' hη'.le
    push_cast; linarith
  have h₃ : E ^ (1-θ) ≤ (3*C) * z ^ (1-η) := by
    apply hls.trans
    nlinarith [mul_le_mul_of_nonneg_left h₁ hC.le, mul_le_mul_of_nonneg_left h₂ hC.le]
  calc
    _ = (E ^ (1-θ)) ^ ((1-p)/(1-θ)) := by
      rw [← Real.rpow_mul hE, mul_div_cancel₀ _ ht'.ne']
    _ ≤ (3*C * z ^ (1-η)) ^ ((1-p)/(1-θ)) :=
      Real.rpow_le_rpow (by positivity) h₃ (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hz]

lemma exponent_ge_one {p θ η : ℝ} (ht : θ < 1 / 2) (hslack : η * (1-p) ≤ θ-p) :
    1 ≤ (1-η)*((1-p)/(1-θ)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 1-θ)]
  linarith

lemma contract_power {x δ q : ℝ} (hx : 0 ≤ x) (hx' : x ≤ δ) (hq : 1 < q) :
    x ^ q ≤ δ ^ (q-1) * x := by
  calc
    _ = x ^ (q-1) * x := by
      have hh := Real.rpow_add_of_nonneg hx (show 0 ≤ q-1 by linarith) zero_le_one
      rwa [sub_add_cancel, Real.rpow_one] at hh
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hx' (by linarith)) hx

/-- The Gaussian radius recurrence, with q the squared expansion factor.
The optional cap contributes r times the preceding weight. The forcing w
vanishes in the flat case and is bounded by z² in the curved case. -/
theorem gaussian_rates {E a z w : ℕ → ℝ} {p θ η C q δ r : ℝ}
    (hp : 0 < p) (hpt : p < θ) (ht : θ < 1 / 2)
    (hη : 0 ≤ η) (hslack : η * (1-p) ≤ θ-p) (hC : 0 < C)
    (hq : 1 < q) (hδ : 0 < δ) (hδ' : δ < 1)
    (hr : 0 ≤ r) (hr' : r < 1)
    (hE : ∀ j, 0 ≤ E j) (ha : ∀ j, 0 ≤ a j)
    (haz : ∀ j, a j ≤ z j) (hz : ∀ j, z j ≤ δ)
    (hw : ∀ j, 0 ≤ w j) (hwz : ∀ j, w j ≤ (z j)^2)
    (hd : ∀ j, E j - E (j+1) = (a j)^2)
    (hrec : ∀ j, z (j+1) ≤ max (a (j+1)) (max (z j ^ q) (r * z j)))
    (hls : ∀ j, E (j+1) ^ (1-θ) ≤ C * (a j + z j ^ (1-η) + w j ^ (1-θ))) :
    Summable a ∧ Summable z ∧
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n →
      E n ≤ M * (n : ℝ) ^ (-(1 / (1-2*p))) ∧
      (z n)^2 ≤ M * (n : ℝ) ^ (-(1 / (1-2*p))) ∧
      (∑' j : ℕ, a (n+j)) ≤ M * (n : ℝ) ^ (-(p / (1-2*p))) := by
  have hz0 (j : ℕ) := (ha j).trans (haz j)
  have hz1 (j : ℕ) := (hz j).trans hδ'.le
  refine delayed_rates (K := (3*C) ^ ((1-p)/(1-θ))) (ρ := max (δ ^ (q-1)) r)
    hp (by linarith) (by positivity) (hr.trans (le_max_right _ _))
    (max_lt (Real.rpow_lt_one hδ.le hδ' (by linarith)) hr') hE ha haz hz1 hd ?_ ?_
  · intro j
    apply (hrec j).trans
    apply max_le_max le_rfl
    exact max_le ((contract_power (hz0 j) (hz j) hq).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hz0 j)))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hz0 j))
  · intro j
    apply (reduce_ls hp hpt ht hη hslack hC (hE _) (haz j) (hz0 j) (hz1 j)
      (hw j) (hwz j) (hls j)).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_le_one (hz0 j) (hz1 j) (exponent_ge_one ht hslack)) (by positivity)


/-- Absorb the delay by summing one shifted copy of the finite prefix. -/
lemma sum_absorb {W T : ℕ → ℝ} (hW : ∀ i, 0 ≤ W i)
    (h₀ : W 0 ≤ T 0) (N : ℕ)
    (h : ∀ i < N, W (i+1) ≤ T (i+1) + W i / 2) :
    ∑ i ∈ range (N+1), W i ≤ 2 * ∑ i ∈ range (N+1), T i := by
  have hsum := sum_le_sum (s := range N) fun i hi => h i (mem_range.mp hi)
  simp only [sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul] at hsum
  have heq := sum_range_succ' W N
  rw [sum_range_succ W] at heq
  rw [sum_range_succ W, sum_range_succ' T]
  linarith [hW N]

/-- Finite-prefix lemma with an external error B. Here Z is the Gaussian
weight raised to the improved exponent κ. Only the amplitudes must be small:
the initial-radius and cap contributions may exceed the threshold δ. -/
theorem finite_length {E a Z B : ℕ → ℝ} {p K q δ : ℝ} {N : ℕ}
    (hp : 0 < p) (hp' : p < 1/2) (hK : 0 < K) (hq : 1 < q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hsmall : δ ^ (q-1) ≤ 1/2)
    (hE : ∀ j, 0 ≤ E j) (ha : ∀ j, 0 ≤ a j) (ham : ∀ j, a j ≤ δ)
    (hZ : ∀ j, 0 ≤ Z j) (hB : ∀ j, 0 ≤ B j) (hBq : ∀ j, B j ^ q ≤ B (j+1))
    (hd : ∀ j ≤ N, E j - E (j+1) = (a j)^2)
    (hinit : Z 0 ≤ max (a 0) (B 0))
    (hrec : ∀ j, Z (j+1) ≤ max (a (j+1)) (max (Z j ^ q) (B (j+1))))
    (hls : ∀ j ≤ N, E (j+1) ^ (1-p) ≤ K * Z j) :
    ∑ j ∈ range (N+1), a j ≤
      2 * ((K+1) / p * E 0 ^ p + ∑ j ∈ range (N+1), B j) := by
  let W (j : ℕ) := max (a j) (Z j)
  let G (j : ℕ) := (K+1) / p * (E j ^ p - E (j+1) ^ p)
  have hW (j : ℕ) : 0 ≤ W j := (ha _).trans (le_max_left _ _)
  have hG (j : ℕ) (hj : j ≤ N) : 0 ≤ G j := by
    have hdec : E (j+1) ≤ E j := sub_nonneg.mp ((hd j hj).symm ▸ sq_nonneg _)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.rpow_le_rpow (hE _) hdec hp.le))
  have good (j : ℕ) (hj : j ≤ N) (hg : Z j ≤ a j) : W j ≤ G j := by
    have hls' := (hls j hj).trans (mul_le_mul_of_nonneg_left hg hK.le)
    have haug := augmented_ls hp hp' (hE _) (ha j) ((ham j).trans hδ') hls'
    rw [← hd j hj, add_sub_cancel] at haug
    have hstep := length_step (hE (j+1)) (ha j) hp hp' (by positivity : 0 < K+1)
      zero_lt_one (by rw [one_mul, hd j hj]) haug
    rw [mul_one] at hstep
    simpa only [W, max_eq_left hg] using hstep
  have hsize (j : ℕ) : Z j ≤ max δ (B j) := by
    induction j with
    | zero => exact hinit.trans (max_le_max (ham 0) le_rfl)
    | succ j ih =>
      apply (hrec j).trans
      refine max_le ((ham _).trans (le_max_left _ _)) (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.mp ih with hs | hs
      · exact ((Real.rpow_le_rpow (hZ j) hs (by linarith : 0 ≤ q)).trans
          (Real.rpow_le_self_of_le_one hδ.le hδ' hq.le)).trans (le_max_left _ _)
      · exact ((Real.rpow_le_rpow (hZ j) hs (by linarith : 0 ≤ q)).trans (hBq j)).trans
          (le_max_right _ _)
  have h₀ : W 0 ≤ G 0 + B 0 := by
    rcases le_total (Z 0) (a 0) with hg | hb
    · exact (good 0 (Nat.zero_le _) hg).trans (le_add_of_nonneg_right (hB _))
    · rcases le_max_iff.mp hinit with hg | h
      · exact (good 0 (Nat.zero_le _) hg).trans (le_add_of_nonneg_right (hB _))
      · exact (max_le (hb.trans h) h).trans (le_add_of_nonneg_left (hG 0 (Nat.zero_le _)))
  have hs (j : ℕ) (hj : j < N) : W (j+1) ≤ G (j+1) + B (j+1) + W j / 2 := by
    have hw := hW j
    have hg := hG (j+1) hj
    have hb := hB (j+1)
    by_cases h : Z (j+1) ≤ a (j+1)
    · linarith [good (j+1) hj h]
    rw [show W (j+1) = Z (j+1) from max_eq_right (le_of_not_ge h)]
    have hbad := (le_max_iff.mp (hrec j)).resolve_left h
    rcases le_max_iff.mp hbad with hmax | hmax
    · rcases le_max_iff.mp (hsize j) with hsmall' | hlarge
      · have hcontr := (contract_power (hZ _) hsmall' hq).trans
          (mul_le_mul_of_nonneg_right hsmall (hZ j))
        linarith [show Z j ≤ W j from le_max_right _ _]
      · have hinj := (Real.rpow_le_rpow (hZ _) hlarge (by linarith : 0 ≤ q)).trans (hBq j)
        linarith
    · linarith
  have htotal := sum_absorb (T := fun i => G i + B i) hW h₀ N hs
  rw [sum_add_distrib] at htotal
  have htel : ∑ j ∈ range (N+1), G j ≤ (K+1)/p * E 0 ^ p := by
    unfold G
    rw [← mul_sum, sum_range_sub' (fun i => E i ^ p)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (hE _) _)) (by positivity)
  apply (sum_le_sum (s := range (N+1)) (fun j _ => show a j ≤ W j from le_max_left _ _)).trans
  linarith

end MCFAllTimesUniqueness.Delayed
