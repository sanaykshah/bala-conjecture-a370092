import Mathlib
open Finset Nat

noncomputable def a (n : ℕ) : ℚ :=
  match n with
  | 0 => 1
  | m_plus_one@(m + 1) =>
    let sum_val : ℚ := Finset.sum (Finset.range m_plus_one) (fun k =>
      let j : ℕ := k + 1
      let a_term : ℚ := a (m_plus_one - j)
      let coeff_factor : ℚ := 1 - (-1 : ℚ)^j - (-2 : ℚ)^j
      (m_plus_one.choose j : ℚ) * coeff_factor * a_term)
    (-1 : ℚ)^m_plus_one + (1 / 2) * sum_val

def eventually_periodic {α : Type*} (f : ℕ → α) (P : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (n + P) = f n

noncomputable def a_mod_k (k : ℕ) (n : ℕ) : ZMod k := Int.cast (a n).num

namespace A370092

/-! ### 1. The recurrence and integrality -/

theorem a_zero : a 0 = 1 := by rw [a]

theorem a_succ (m : ℕ) : a (m + 1) = (-1 : ℚ)^(m+1) + (1 / 2) *
    ∑ k ∈ range (m + 1), ((m+1).choose (k+1) : ℚ) * (1 - (-1 : ℚ)^(k+1) - (-2 : ℚ)^(k+1)) *
      a (m + 1 - (k + 1)) := by
  rw [a]

theorem coef_even (i : ℕ) : ∃ w : ℤ, (1 - (-1 : ℚ)^(i+1) - (-2 : ℚ)^(i+1)) = 2 * w := by
  rcases Nat.even_or_odd (i+1) with h | h
  · refine ⟨(-2)^i, ?_⟩
    rw [h.neg_one_pow]; push_cast; ring
  · refine ⟨1 + (-2)^i, ?_⟩
    rw [h.neg_one_pow]; push_cast; ring

theorem a_int : ∀ n, ∃ z : ℤ, a n = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨1, by simp [a_zero]⟩
    | succ m =>
      rw [a_succ]
      have : ∀ k ∈ range (m+1), ∃ z : ℤ, ((m+1).choose (k+1) : ℚ) *
          (1 - (-1 : ℚ)^(k+1) - (-2 : ℚ)^(k+1)) * a (m + 1 - (k + 1)) = 2 * z := by
        intro k hk
        obtain ⟨w, hw⟩ := coef_even k
        obtain ⟨z, hz⟩ := ih (m + 1 - (k+1)) (by omega)
        exact ⟨(m+1).choose (k+1) * w * z, by rw [hw, hz]; push_cast; ring⟩
      choose! f hf using this
      refine ⟨(-1)^(m+1) + ∑ k ∈ range (m+1), f k, ?_⟩
      rw [Finset.sum_congr rfl hf, ← Finset.mul_sum]; push_cast; ring

/-- The integer sequence. -/
noncomputable def A (n : ℕ) : ℤ := (a n).num

theorem A_cast (n : ℕ) : (A n : ℚ) = a n := by
  obtain ⟨z, hz⟩ := a_int n
  simp [A, hz]

/-! ### 2. The coefficients `c m` of `(1+y)/(1-y^2-y^3/2)` -/

def c : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | (m+3) => c (m+1) + c m / 2

theorem c_rec (m : ℕ) : c (m+3) = c (m+1) + c m / 2 := by rw [c]

theorem c_int : ∀ m, ∃ z : ℤ, c m * 2^(m/3) = z := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact ⟨1, by simp [c]⟩
    | 1 => exact ⟨1, by simp [c]⟩
    | 2 => exact ⟨1, by simp [c]⟩
    | m+3 =>
      obtain ⟨z1, h1⟩ := ih (m+1) (by omega)
      obtain ⟨z0, h0⟩ := ih m (by omega)
      have e3 : (m+3)/3 = m/3 + 1 := by omega
      obtain ⟨d, hd⟩ : ∃ d, m/3 + 1 = (m+1)/3 + d := ⟨m/3+1 - (m+1)/3, by omega⟩
      refine ⟨z1 * 2^d + z0, ?_⟩
      have hp : (2:ℚ)^(m/3+1) = 2^((m+1)/3) * 2^d := by rw [← pow_add, hd]
      rw [c_rec, e3]
      push_cast
      rw [← h1, ← h0]
      calc (c (m+1) + c m / 2) * 2^(m/3+1)
          = c (m+1) * 2^(m/3+1) + c m * 2^(m/3) := by rw [pow_succ]; ring
        _ = _ := by rw [hp]; ring

/-! ### 3. Surjection numbers and the power series identity -/

/-- `surj n m = m! * S(n,m)`, as an alternating sum. -/
def surj (n m : ℕ) : ℤ := ∑ j ∈ range (m+1), (-1)^(j+m) * (m.choose j : ℤ) * (j:ℤ)^n

open PowerSeries

noncomputable def F : ℚ⟦X⟧ := PowerSeries.mk fun n => a n / n !
noncomputable def y : ℚ⟦X⟧ := exp ℚ - 1

theorem coeff_y_pow (n m : ℕ) : coeff n (y ^ m) = surj n m / n ! := by
  rw [y, sub_pow]
  simp only [map_sum, one_pow, mul_one]
  unfold surj; push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ((-1 : ℚ⟦X⟧)^(j+m) * exp ℚ ^ j * (m.choose j : ℚ⟦X⟧))
      = PowerSeries.C ((-1:ℚ)^(j+m) * m.choose j) * rescale (j:ℚ) (exp ℚ) := by
    rw [exp_pow_eq_rescale_exp]; simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  rw [this, coeff_C_mul, coeff_rescale, coeff_exp]
  simp
  ring

theorem F_rec : F * (1 - exp ℚ + rescale (-1:ℚ) (exp ℚ) + rescale (-2:ℚ) (exp ℚ))
    = 2 * rescale (-1:ℚ) (exp ℚ) := by
  have hK : ∀ k, coeff k (1 - exp ℚ + rescale (-1:ℚ) (exp ℚ) + rescale (-2:ℚ) (exp ℚ))
      = (if k = 0 then (1:ℚ) else 0) + (- 1 + (-1)^k + (-2)^k) / (k ! : ℚ) := by
    intro k
    simp only [map_add, map_sub, coeff_one, coeff_rescale, coeff_exp]
    simp
    ring
  ext n
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (1 - exp ℚ + rescale (-1:ℚ) (exp ℚ) + rescale (-2:ℚ) (exp ℚ)) * coeff j F),
    two_mul, map_add, coeff_rescale, coeff_exp]
  simp only [hK, F, coeff_mk]
  cases n with
  | zero => simp [a_zero]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have key : ∀ k ∈ range (m+1),
        ((if k + 1 = 0 then (1:ℚ) else 0) + (- 1 + (-1:ℚ)^(k+1) + (-2)^(k+1)) / ((k+1)! : ℚ)) *
          (a (m+1-(k+1)) / (m+1-(k+1))!)
        = -(1/(m+1)!) * (((m+1).choose (k+1) : ℚ) * (1 - (-1 : ℚ)^(k+1) - (-2 : ℚ)^(k+1)) *
            a (m + 1 - (k + 1))) := by
      intro k hk
      have hk' : k + 1 ≤ m + 1 := by simp at hk; omega
      rw [Nat.cast_choose ℚ hk']
      have h1 : ((k+1)! : ℚ) ≠ 0 := by positivity
      have h2 : ((m+1-(k+1))! : ℚ) ≠ 0 := by positivity
      have h3 : ((m+1)! : ℚ) ≠ 0 := by positivity
      simp only [Nat.succ_ne_zero, if_false]
      field_simp
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, a_succ m]
    have h3 : ((m+1)! : ℚ) ≠ 0 := by positivity
    simp
    field_simp
    ring

theorem F_alg : F * (2 - 2 * y^2 - y^3) = 2 * (1 + y) := by
  have h1 := F_rec
  have h2 : exp ℚ * rescale (-1:ℚ) (exp ℚ) = 1 := exp_mul_exp_neg_eq_one
  have h3 : rescale (-2:ℚ) (exp ℚ) = rescale (-1:ℚ) (exp ℚ) * rescale (-1:ℚ) (exp ℚ) := by
    rw [exp_mul_exp_eq_exp_add]; norm_num
  rw [h3] at h1
  rw [y]
  linear_combination (exp ℚ)^2 * h1 +
    (-F * (exp ℚ + exp ℚ * rescale (-1:ℚ) (exp ℚ) + 1) + 2 * exp ℚ) * h2

theorem G_alg (γ : ℕ → ℚ⟦X⟧) (h0 : γ 0 = 1) (h1 : γ 1 = 1) (h2 : γ 2 = 1)
    (hr : ∀ m, 2 * γ (m+3) = 2 * γ (m+1) + γ m) (M : ℕ) :
    (∑ m ∈ range (M+3), γ m * y^m) * (2 - 2*y^2 - y^3)
      = 2*(1+y) - 2 * γ (M+3) * y^(M+3) - 2 * γ (M+4) * y^(M+4) - γ (M+2) * y^(M+5) := by
  induction M with
  | zero =>
    have e3 : 2 * γ 3 = 2 * γ 1 + γ 0 := hr 0
    have e4 : 2 * γ 4 = 2 * γ 2 + γ 1 := hr 1
    rw [h0, h1] at e3
    rw [h1, h2] at e4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, zero_add]
    linear_combination (y^3) * e3 + y^4 * e4
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have := hr (M+2)
    linear_combination (y^(M+5)) * this

theorem a_repr (N n : ℕ) (hN : 2 ≤ N) (hn : n ≤ N) :
    a n = ∑ m ∈ range (N+1), c m * surj n m := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  set G : ℚ⟦X⟧ := ∑ m ∈ range (M+3), PowerSeries.C (c m) * y^m with hG
  set W : ℚ⟦X⟧ := 2 - 2*y^2 - y^3 with hW
  have hGW := G_alg (fun m => PowerSeries.C (c m)) (by simp [c]) (by simp [c]) (by simp [c])
    (fun m => by
      show (2:ℚ⟦X⟧) * PowerSeries.C (c (m+3)) = 2 * PowerSeries.C (c (m+1)) + PowerSeries.C (c m)
      rw [show c m = 2 * c (m+3) - 2 * c (m+1) by rw [c_rec]; ring]
      simp only [map_sub, map_mul, map_ofNat]; ring) M
  have hFW := F_alg
  have hy0 : constantCoeff y = 0 := by simp [y]
  have hW0 : constantCoeff W ≠ 0 := by
    rw [hW, map_sub, map_sub, map_mul, map_pow, map_pow, hy0, map_ofNat]; norm_num
  have hXy : (X : ℚ⟦X⟧) ∣ y := X_dvd_iff.mpr hy0
  have hdiff : F - G = y^(M+3) * ((2 * PowerSeries.C (c (M+3)) + 2 * PowerSeries.C (c (M+4)) * y
      + PowerSeries.C (c (M+2)) * y^2) * W⁻¹) := by
    have hinv := PowerSeries.mul_inv_cancel W hW0
    have e : (F - G) * W = y^(M+3) * (2 * PowerSeries.C (c (M+3)) + 2 * PowerSeries.C (c (M+4)) * y
      + PowerSeries.C (c (M+2)) * y^2) := by
      rw [sub_mul, hFW, hGW]; ring
    calc F - G = (F - G) * W * W⁻¹ := by rw [mul_assoc, hinv, mul_one]
      _ = _ := by rw [e]; ring
  have hdvd : (X : ℚ⟦X⟧)^(M+3) ∣ F - G := by
    rw [hdiff]; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hXy _) _
  have hc := X_pow_dvd_iff.mp hdvd n (by omega)
  rw [map_sub, sub_eq_zero] at hc
  have hF : coeff n F = a n / n ! := by simp [F]
  have hGc : coeff n G = (∑ m ∈ range (M+3), c m * surj n m) / n ! := by
    rw [hG, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_C_mul, coeff_y_pow]; ring
  rw [hF, hGc] at hc
  have hn0 : (n ! : ℚ) ≠ 0 := by positivity
  have := (div_left_inj' hn0).mp hc
  rw [this]

/-! ### 4. Reduction of congruences for `A` to congruences for `surj` -/

theorem key_identity (n P N : ℕ) (hN : 2 ≤ N) (h : n + P ≤ N) :
    ∃ z : ℕ → ℤ, 2^N * (A (n+P) - A n) =
      ∑ m ∈ range (N+1), z m * 2^(N - m/3) * (surj (n+P) m - surj n m) := by
  choose z hz using c_int
  refine ⟨z, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [A_cast, A_cast, a_repr N (n+P) hN h, a_repr N n hN (by omega), ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m/3 ≤ N := by simp at hm; omega
  rw [← hz m, show (2:ℚ)^N = 2^(m/3) * 2^(N-m/3) by rw [← pow_add]; congr 1; omega]
  ring

theorem dvd_of_coprime (q : ℤ) (hq : IsCoprime q 2) (n P : ℕ)
    (h : ∀ m, q ∣ surj (n+P) m - surj n m) : q ∣ A (n+P) - A n := by
  obtain ⟨z, hz⟩ := key_identity n P (n+P+2) (by omega) (by omega)
  have : q ∣ 2^(n+P+2) * (A (n+P) - A n) := by
    rw [hz]; exact Finset.dvd_sum fun m _ => Dvd.dvd.mul_left (h m) _
  exact (hq.pow_right).dvd_of_dvd_mul_left this

theorem dvd_of_two (e n P : ℕ)
    (h : ∀ m, (2:ℤ)^(e + m/3) ∣ surj (n+P) m - surj n m) : (2:ℤ)^e ∣ A (n+P) - A n := by
  obtain ⟨z, hz⟩ := key_identity n P (n+P+2) (by omega) (by omega)
  have : (2:ℤ)^(n+P+2) * 2^e ∣ 2^(n+P+2) * (A (n+P) - A n) := by
    rw [hz]
    refine Finset.dvd_sum fun m hm => ?_
    have hm' : m/3 ≤ n+P+2 := by simp at hm; omega
    obtain ⟨w, hw⟩ := h m
    rw [hw]
    refine ⟨z m * w, ?_⟩
    have : (2:ℤ)^(n+P+2) * 2^e = 2^(n+P+2-m/3) * 2^(e+m/3) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]; ring
  exact (mul_dvd_mul_iff_left (by positivity)).mp this

theorem surj_sub (n P m : ℕ) : surj (n+P) m - surj n m =
    ∑ j ∈ range (m+1), (-1)^(j+m) * (m.choose j : ℤ) * ((j:ℤ)^n * ((j:ℤ)^P - 1)) := by
  simp only [surj, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### 5. Odd prime powers -/

theorem odd_prime_dvd (p e P n m : ℕ) (hp : p.Prime) (hP : φ (p^e) ∣ P) (hn : e ≤ n) :
    ((p^e : ℕ) : ℤ) ∣ surj (n+P) m - surj n m := by
  rw [surj_sub]
  refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
  by_cases hj : p ∣ j
  · apply Dvd.dvd.mul_right
    have : p^e ∣ j^n := (pow_dvd_pow p hn).trans (pow_dvd_pow_of_dvd hj n)
    exact_mod_cast this
  · apply Dvd.dvd.mul_left
    have hc : Nat.Coprime j (p^e) :=
      Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hj).symm
    obtain ⟨s, rfl⟩ := hP
    have h1 := (Nat.ModEq.pow_totient hc).pow s
    rw [← pow_mul, one_pow] at h1
    have h2 := Nat.modEq_iff_dvd.mp h1.symm
    simpa using h2

/-! ### 6. Powers of two -/

/-- `D l G = (Δ^l G)(0)` as an explicit sum. -/
def D (l : ℕ) (G : ℕ → ℤ) : ℤ := ∑ u ∈ range (l+1), (-1)^(u+l) * (l.choose u : ℤ) * G u

theorem surj_eq_D (n m : ℕ) : surj n m = D m (fun j => (j:ℤ)^n) := rfl

theorem neg_one_pow_sub {j m : ℕ} (h : j ≤ m) : (-1:ℤ)^(m-j) = (-1)^(j+m) := by
  rw [show j + m = (m-j) + 2*j by omega, pow_add, pow_mul]; simp

theorem fwdDiff_nat_eq_D (G : ℕ → ℤ) (l : ℕ) : (fwdDiff (1:ℕ))^[l] G 0 = D l G := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold D
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [neg_one_pow_sub (by simp at hj; omega)]
  simp

theorem fwdDiff_int_eq (n l : ℕ) : (fwdDiff (1:ℤ))^[l] (fun r : ℤ => r^n) 0 = surj n l := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold surj
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [neg_one_pow_sub (by simp at hj; omega)]
  simp

theorem surj_eq_zero {n m : ℕ} (h : n < m) : surj n m = 0 := by
  rw [← fwdDiff_int_eq, fwdDiff_iter_pow_eq_zero_of_lt h]; rfl

theorem surj_succ (k m : ℕ) : surj (k+1) (m+1) = (m+1) * (surj k m + surj k (m+1)) := by
  have hT : (fwdDiff (1:ℕ))^[m] (fun j : ℕ => (j:ℤ)^k) 1
      = ∑ j ∈ range (m+1), (-1)^(j+m) * (m.choose j : ℤ) * ((j:ℤ)+1)^k := by
    rw [fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [neg_one_pow_sub (by simp at hj; omega)]
    simp only [smul_eq_mul, mul_one]
    push_cast; ring
  have h2 : surj k (m+1) = (fwdDiff (1:ℕ))^[m] (fun j : ℕ => (j:ℤ)^k) 1 - surj k m := by
    rw [surj_eq_D, surj_eq_D, ← fwdDiff_nat_eq_D, ← fwdDiff_nat_eq_D,
      Function.iterate_succ_apply']
    simp [fwdDiff]
  have h3 : surj k m + surj k (m+1)
      = ∑ j ∈ range (m+1), (-1)^(j+m) * (m.choose j : ℤ) * ((j:ℤ)+1)^k := by
    rw [h2, hT]; ring
  rw [h3]
  unfold surj
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ((m+1).choose (j+1) : ℤ) * (j+1) = (m+1) * m.choose j := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
  have hs : (-1:ℤ)^(j+1+(m+1)) = (-1)^(j+m) := by
    rw [show j+1+(m+1) = j+m+2 by ring, pow_add]; simp
  push_cast
  rw [hs, pow_succ]
  linear_combination (-1)^(j+m) * ((j:ℤ)+1)^k * hc

theorem factorial_dvd_surj : ∀ k m, ((m ! : ℕ) : ℤ) ∣ surj k m := by
  intro k
  induction k with
  | zero =>
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [surj_eq_zero hm]; exact dvd_zero _
  | succ k ih =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [surj_succ, Nat.factorial_succ]
      push_cast
      apply mul_dvd_mul_left
      exact dvd_add (ih m) (Dvd.dvd.trans
        (by exact_mod_cast (Nat.factorial_dvd_factorial (Nat.le_succ m))) (ih (m+1)))

theorem two_pow_dvd_factorial (m : ℕ) : 2^(m/2) ∣ m ! := by
  have h : ∀ k, 2^k ∣ (2*k)! := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1) = (2*k+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
      obtain ⟨w, hw⟩ := ih
      rw [hw]; exact ⟨(k+1)*(2*k+1)*w, by ring⟩
  exact (h (m/2)).trans (Nat.factorial_dvd_factorial (by omega))

theorem two_pow_dvd_surj (k m : ℕ) : (2:ℤ)^(m/2) ∣ surj k m :=
  Dvd.dvd.trans (by exact_mod_cast two_pow_dvd_factorial m) (factorial_dvd_surj k m)

/-! Binomial sums over odd indices -/

def Eo (B m l : ℕ) : ℕ := ∑ u ∈ range B, m.choose (2*u+1) * u.choose l
def Ee (B m l : ℕ) : ℕ := ∑ u ∈ range B, m.choose (2*u) * u.choose l

theorem Eo_succ (B m l : ℕ) : Eo B (m+1) l = Eo B m l + Ee B m l := by
  simp only [Eo, Ee, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Nat.choose_succ_succ' m (2*u)]; ring

theorem Ee_succ (B m l : ℕ) (hB : m ≤ 2 * B) :
    Ee (B+1) (m+1) (l+1) = Ee (B+1) m (l+1) + Eo (B+1) m (l+1) + Eo (B+1) m l := by
  have hz : m.choose (2*B+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [Eo, Ee]
  rw [Finset.sum_range_succ' (fun u => (m+1).choose (2*u) * u.choose (l+1)),
    Finset.sum_range_succ' (fun u => m.choose (2*u) * u.choose (l+1)),
    Finset.sum_range_succ (fun u => m.choose (2*u+1) * u.choose (l+1)),
    Finset.sum_range_succ (fun u => m.choose (2*u+1) * u.choose l), hz]
  simp only [Nat.choose_zero_succ, mul_zero, add_zero, zero_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show 2*(u+1) = 2*u+1+1 by ring, Nat.choose_succ_succ' m (2*u+1),
    Nat.choose_succ_succ' u l]
  ring

theorem Ee_succ_zero (B m : ℕ) (hB : m ≤ 2 * B) :
    Ee (B+1) (m+1) 0 = Ee (B+1) m 0 + Eo (B+1) m 0 := by
  have hz : m.choose (2*B+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [Eo, Ee]
  rw [Finset.sum_range_succ' (fun u => (m+1).choose (2*u) * u.choose 0),
    Finset.sum_range_succ' (fun u => m.choose (2*u) * u.choose 0),
    Finset.sum_range_succ (fun u => m.choose (2*u+1) * u.choose 0), hz]
  simp only [Nat.choose_zero_right, mul_one, mul_zero, add_zero]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show 2*(u+1) = 2*u+1+1 by ring, Nat.choose_succ_succ' m (2*u+1)]
  ring

theorem Eo_two_step (B m l : ℕ) (hB : m ≤ 2 * B) :
    Eo (B+1) (m+2) (l+1) = 2 * Eo (B+1) (m+1) (l+1) + Eo (B+1) m l := by
  rw [show m + 2 = (m+1)+1 by ring, Eo_succ, Ee_succ B m l hB, Eo_succ]; ring

theorem Eo_two_step_zero (B m : ℕ) (hB : m ≤ 2 * B) :
    Eo (B+1) (m+2) 0 = 2 * Eo (B+1) (m+1) 0 := by
  rw [show m + 2 = (m+1)+1 by ring, Eo_succ, Ee_succ_zero B m hB, Eo_succ]; ring

theorem Eo_bound (B : ℕ) : ∀ m, m ≤ 2 * B + 2 → ∀ l, 2^m ∣ 2^(2*l+1) * Eo (B+1) m l := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm l
    match m, ih, hm with
    | 0, _, _ => simp
    | 1, _, _ => exact Dvd.dvd.mul_right (by rw [pow_succ]; exact Dvd.intro_left _ rfl) _
    | m+2, ih, hm =>
      cases l with
      | zero =>
        rw [Eo_two_step_zero B m (by omega)]
        obtain ⟨w, hw⟩ := ih (m+1) (by omega) (by omega) 0
        refine ⟨w, ?_⟩
        have e1 : 2^(2*0+1) * (2 * Eo (B+1) (m+1) 0) = 2 * (2^(2*0+1) * Eo (B+1) (m+1) 0) := by
          ring
        rw [e1, hw]; ring
      | succ l =>
        rw [Eo_two_step B m l (by omega)]
        obtain ⟨w, hw⟩ := ih (m+1) (by omega) (by omega) (l+1)
        obtain ⟨w', hw'⟩ := ih m (by omega) (by omega) l
        refine ⟨w + w', ?_⟩
        have e1 : 2^(2*(l+1)+1) * (2 * Eo (B+1) (m+1) (l+1) + Eo (B+1) m l)
            = 2 * (2^(2*(l+1)+1) * Eo (B+1) (m+1) (l+1)) + 4 * (2^(2*l+1) * Eo (B+1) m l) := by
          ring
        rw [e1, hw, hw']; ring

theorem Eo_eq_zero (B m l : ℕ) (h : m < 2 * l + 1) : Eo B m l = 0 := by
  unfold Eo
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u < l
  · rw [Nat.choose_eq_zero_of_lt hu, mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

theorem Eo_dvd (B m l : ℕ) (hm : m ≤ 2 * B + 2) (hl : 2 * l + 1 ≤ m) :
    2^(m - (2*l+1)) ∣ Eo (B+1) m l := by
  have h := Eo_bound B m hm l
  rw [show m = (2*l+1) + (m - (2*l+1)) by omega, pow_add] at h
  have h' := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h
  rwa [show (2*l+1) + (m - (2*l+1)) = m by omega] at h'

theorem odd_sum_newton (G : ℕ → ℤ) (B m : ℕ) :
    ∑ u ∈ range B, (m.choose (2*u+1) : ℤ) * G u = ∑ l ∈ range B, D l G * (Eo B m l : ℤ) := by
  have hG : ∀ u ∈ range B, G u = ∑ l ∈ range B, (u.choose l : ℤ) * D l G := by
    intro u hu
    have h := shift_eq_sum_fwdDiff_iter (1:ℕ) G u 0
    simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul, fwdDiff_nat_eq_D] at h
    rw [h]
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by simp at hu; omega))
    intro l hl hl'
    simp only [Finset.mem_range] at hl hl'
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [Finset.sum_congr rfl (fun u hu => by rw [hG u hu])]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold Eo
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-! ### 6b. Elementary 2-adic bounds (no 2-adic logarithm needed) -/

theorem two_mul_le_two_pow (s : ℕ) : 2 * s ≤ 2^s := by
  rcases s with _ | s
  · simp
  · have := s.lt_two_pow_self
    rw [pow_succ]; omega

theorem two_pow_dvd_choose (e i : ℕ) (hi : 1 ≤ i) :
    2^(e-1) ∣ 2^(i/2) * (2^(e-1)).choose i := by
  obtain ⟨s, t, ht, hst⟩ := Nat.exists_eq_two_pow_mul_odd (show i ≠ 0 by omega)
  have key : 2^(e-1) * (2^(e-1) - 1).choose (i-1) = (2^(e-1)).choose i * i := by
    have := Nat.succ_mul_choose_eq (2^(e-1) - 1) (i-1)
    simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel Nat.one_le_two_pow,
      Nat.sub_add_cancel hi] at this
    exact this
  have h1 : 2^(e-1) ∣ (2^(e-1)).choose i * 2^s * t := by
    rw [mul_assoc, ← hst, ← key]; exact dvd_mul_right _ _
  have hcop : Nat.Coprime (2^(e-1)) t := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ht)
  have h2 : 2^(e-1) ∣ (2^(e-1)).choose i * 2^s := hcop.dvd_of_dvd_mul_right h1
  have hs : s ≤ i/2 := by
    have h3 : 2^s ≤ i := by rw [hst]; exact Nat.le_mul_of_pos_right _ ht.pos
    have h4 := two_mul_le_two_pow s
    omega
  refine h2.trans ?_
  rw [mul_comm]
  exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 hs) _

theorem choose_add_sub (T n k : ℕ) :
    (n + T).choose k = n.choose k + ∑ i ∈ range k, T.choose (i+1) * n.choose (k - (i+1)) := by
  rw [add_comm n T, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp [add_comm]

def pk (e n k : ℕ) : ℕ := 2^k * ∑ i ∈ range k, (2^(e-1)).choose (i+1) * n.choose (k - (i+1))

theorem pk_dvd (e n k : ℕ) : 2^(e-1 + (k+1)/2) ∣ pk e n k := by
  unfold pk
  rw [Finset.mul_sum]
  refine Finset.dvd_sum fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have h := two_pow_dvd_choose e (i+1) (by omega)
  have e1 : 2^k * ((2^(e-1)).choose (i+1) * n.choose (k - (i+1)))
      = 2^(k - (i+1)/2) * (2^((i+1)/2) * (2^(e-1)).choose (i+1)) * n.choose (k - (i+1)) := by
    rw [show 2^k = 2^(k - (i+1)/2) * 2^((i+1)/2) by rw [← pow_add]; congr 1; omega]; ring
  rw [e1]
  apply Dvd.dvd.mul_right
  exact (pow_dvd_pow 2 (show e-1+(k+1)/2 ≤ (k - (i+1)/2) + (e-1) by omega)).trans
    (by rw [pow_add]; exact Nat.mul_dvd_mul_left _ h)

theorem odd_pow_expand (n N : ℕ) (h : n ≤ N) (u : ℤ) :
    (2*u+1)^n = ∑ k ∈ range (N+1), ((2^k * n.choose k : ℕ) : ℤ) * u^k := by
  have hs : ∑ k ∈ range (n+1), ((2^k * n.choose k : ℕ) : ℤ) * u^k
      = ∑ k ∈ range (N+1), ((2^k * n.choose k : ℕ) : ℤ) * u^k := by
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [← hs, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; ring

theorem DG_dvd (e n l : ℕ) :
    (2:ℤ)^(e-1+l) ∣ D l (fun u : ℕ => (2*(u:ℤ)+1)^n * ((2*(u:ℤ)+1)^(2^(e-1)) - 1)) := by
  have hG : (fun u : ℕ => (2*(u:ℤ)+1)^n * ((2*(u:ℤ)+1)^(2^(e-1)) - 1))
      = fun u : ℕ => ∑ k ∈ range (n+2^(e-1)+1), (pk e n k : ℤ) * (u:ℤ)^k := by
    funext u
    rw [show (2*(u:ℤ)+1)^n * ((2*(u:ℤ)+1)^(2^(e-1)) - 1)
        = (2*(u:ℤ)+1)^(n+2^(e-1)) - (2*(u:ℤ)+1)^n by ring,
      odd_pow_expand (n+2^(e-1)) (n+2^(e-1)) le_rfl, odd_pow_expand n (n+2^(e-1)) (Nat.le_add_right _ _),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [choose_add_sub (2^(e-1)) n k]
    unfold pk
    push_cast; ring
  rw [hG]
  unfold D
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.dvd_sum fun k _ => ?_
  have hk' : ∑ u ∈ range (l+1), (-1:ℤ)^(u+l) * (l.choose u : ℤ) * ((pk e n k : ℤ) * (u:ℤ)^k)
      = (pk e n k : ℤ) * surj k l := by
    unfold surj; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  rw [hk']
  by_cases hk : k < l
  · rw [surj_eq_zero hk, mul_zero]; exact dvd_zero _
  · have h1 : (2:ℤ)^(e-1+(k+1)/2) ∣ (pk e n k : ℤ) := by
      exact_mod_cast pk_dvd e n k
    have h2 := two_pow_dvd_surj k l
    exact (pow_dvd_pow 2 (show e-1+l ≤ (e-1+(k+1)/2) + l/2 by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul h1 h2)

theorem three_pow_sub_one (r : ℕ) : (2:ℤ)^(r+3) ∣ 3^(2^(r+1)) - 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have h0 : (2:ℤ) ∣ 3^(2^(r+1)) - 1 := by
      have := sub_dvd_pow_sub_pow (3:ℤ) 1 (2^(r+1)); norm_num at this; exact this
    have h2 : (2:ℤ) ∣ 3^(2^(r+1)) + 1 := by
      obtain ⟨w, hw⟩ := h0; exact ⟨w + 1, by linear_combination hw⟩
    have e1 : (3:ℤ)^(2^(r+1+1)) - 1 = (3^(2^(r+1)) - 1) * (3^(2^(r+1)) + 1) := by
      rw [pow_succ 2 (r+1), pow_mul]; ring
    rw [e1, show r+1+3 = (r+3)+1 by ring, pow_succ]
    exact mul_dvd_mul ih h2

theorem sum_range_two_mul (f : ℕ → ℤ) (B : ℕ) :
    ∑ j ∈ range (2*B), f j = ∑ u ∈ range B, (f (2*u) + f (2*u+1)) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show 2*(B+1) = 2*B+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

/-- Main 2-adic estimate. -/
theorem two_adic (e n m : ℕ) (he : 2 ≤ e) (hn : 3 * e + 2 ≤ n) :
    (2:ℤ)^(e + m/3) ∣ surj (n + 2^(e-1)) m - surj n m := by
  by_cases hm : 6 * e + 6 ≤ m
  · exact (pow_dvd_pow 2 (by omega)).trans
      (dvd_sub (two_pow_dvd_surj _ m) (two_pow_dvd_surj n m))
  by_cases hm3 : m = 3
  · subst hm3
    obtain ⟨r, rfl⟩ : ∃ r, e = r + 2 := ⟨e-2, by omega⟩
    have hn0 : n ≠ 0 := by omega
    rw [surj_sub, show r + 2 + 3/3 = r + 3 by omega, show r + 2 - 1 = r + 1 by omega]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [zero_pow hn0]
    apply dvd_add
    · rw [dvd_neg]
      apply Dvd.dvd.mul_left
      apply Dvd.dvd.mul_right
      exact pow_dvd_pow 2 (by omega)
    · exact Dvd.dvd.mul_left (three_pow_sub_one r) _
  -- general case: 3 ≠ m < 6e+6
  have hB : m + 1 ≤ 2 * (m/2 + 1) := by omega
  rw [surj_sub, Finset.sum_subset (Finset.range_subset_range.mpr hB) (fun j _ hj => by
      simp only [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp),
    sum_range_two_mul, Finset.sum_add_distrib]
  apply dvd_add
  · -- even j: every term is divisible by 2^n
    refine Finset.dvd_sum fun u _ => ?_
    apply Dvd.dvd.mul_left
    apply Dvd.dvd.mul_right
    have : (2:ℤ)^n ∣ ((2*u : ℕ) : ℤ)^n := by
      push_cast; rw [mul_pow]; exact Dvd.intro _ rfl
    exact (pow_dvd_pow 2 (by omega)).trans this
  · -- odd j: Newton expansion + binomial divisibility
    have hodd : ∀ u ∈ range (m/2+1), (-1:ℤ)^(2*u+1+m) * (m.choose (2*u+1) : ℤ) *
        (((2*u+1 : ℕ):ℤ)^n * (((2*u+1:ℕ):ℤ)^(2^(e-1)) - 1))
        = (-1)^(m+1) * ((m.choose (2*u+1) : ℤ) *
          (fun u : ℕ => (2*(u:ℤ)+1)^n * ((2*(u:ℤ)+1)^(2^(e-1)) - 1)) u) := by
      intro u _
      have h1 : (-1:ℤ)^(2*u+1+m) = (-1)^(m+1) := by
        rw [show 2*u+1+m = (m+1) + 2*u by ring, pow_add, pow_mul]; simp
      rw [h1]; push_cast; ring
    rw [Finset.sum_congr rfl hodd, ← Finset.mul_sum, odd_sum_newton]
    apply Dvd.dvd.mul_left
    refine Finset.dvd_sum fun l _ => ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp [D]
    by_cases h2l : m < 2*l+1
    · rw [Eo_eq_zero _ _ _ h2l]; simp
    · have h1 := DG_dvd e n l
      have h2 : (2:ℤ)^(m-(2*l+1)) ∣ (Eo (m/2+1) m l : ℤ) := by
        exact_mod_cast Eo_dvd (m/2) m l (by omega) (by omega)
      exact (pow_dvd_pow 2 (show e + m/3 ≤ (e-1+l) + (m-(2*l+1)) by omega)).trans
        (by rw [pow_add]; exact mul_dvd_mul h1 h2)

theorem two_pow_period (e : ℕ) (he : 2 ≤ e) (n : ℕ) (hn : 3 * e + 2 ≤ n) :
    (2:ℤ)^e ∣ A (n + 2^(e-1)) - A n :=
  dvd_of_two e n _ fun m => two_adic e n m he hn

theorem telescope (q : ℤ) (T N0 : ℕ) (h : ∀ n, N0 ≤ n → q ∣ A (n+T) - A n) :
    ∀ s n, N0 ≤ n → q ∣ A (n + T * s) - A n := by
  intro s
  induction s with
  | zero => intro n _; simp
  | succ s ih =>
    intro n hn
    have h1 := ih n hn
    have h2 := h (n + T * s) (by omega)
    have : A (n + T * (s+1)) - A n = (A (n + T * s + T) - A (n + T*s)) + (A (n + T*s) - A n) := by
      rw [show n + T * (s+1) = n + T * s + T by ring]; ring
    rw [this]; exact dvd_add h2 h1

/-! ### 7. Assembly -/

theorem main_dvd (k : ℕ) (hk : 2 < k) (n : ℕ) (hn : 3 * k + 8 ≤ n) :
    (k : ℤ) ∣ A (n + φ k) - A n := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  rw [← Int.natCast_dvd]
  have hφ : φ (p^e) ∣ φ k := Nat.totient_dvd_of_dvd hpe
  have he : e < k := lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.le_of_dvd (by omega) hpe)
  rcases hp.eq_two_or_odd' with rfl | hodd
  · -- p = 2
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · simp
    push_cast
    by_cases he2 : 2 ≤ e
    · have hT : 2^(e-1) ∣ φ k := by
        have : φ (2^e) = 2^(e-1) := by
          rw [Nat.totient_prime_pow hp hepos]; simp
        rwa [this] at hφ
      obtain ⟨s, hs⟩ := hT
      rw [hs]
      exact telescope _ _ (3*e+2) (fun n hn => two_pow_period e he2 n hn) s n (by omega)
    · have he1 : e = 1 := by omega
      subst he1
      obtain ⟨s, hs⟩ := (Nat.totient_even hk).two_dvd
      have h4 := telescope _ _ (3*2+2) (fun n hn => two_pow_period 2 le_rfl n hn) s n (by omega)
      rw [hs]
      exact Dvd.dvd.trans (by norm_num) h4
  · -- p odd
    have hcop0 : IsCoprime ((p^e : ℕ) : ℤ) ((2 : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.pow_left e ((Nat.coprime_primes hp Nat.prime_two).mpr
        (by rintro rfl; exact (Nat.not_odd_iff_even.mpr even_two) hodd))
    have hcop : IsCoprime ((p^e : ℕ) : ℤ) 2 := by exact_mod_cast hcop0
    exact dvd_of_coprime _ hcop n (φ k) fun m => odd_prime_dvd p e (φ k) n m hp hφ (by omega)

end A370092

open A370092 in
theorem oeis_370092_conjecture_0 (k : ℕ) (hk : 2 < k) :
    ∃ P : ℕ, P ∣ totient k ∧ eventually_periodic (a_mod_k k) P := by
  refine ⟨φ k, dvd_rfl, 3 * k + 8, fun n hn => ?_⟩
  unfold a_mod_k
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h := main_dvd k hk n hn
  have : (a n).num - (a (n + φ k)).num = -(A (n + φ k) - A n) := by simp only [A]; ring
  rw [this]
  exact (dvd_neg).mpr h

#print axioms oeis_370092_conjecture_0
