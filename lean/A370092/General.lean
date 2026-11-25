import Mathlib
/-!
# Eventual periodicity for e.g.f.s `G(e^x - 1)` with dyadic coefficients

Let `c : ℕ → ℚ` satisfy `c m * 2^⌊(2m-1)/5⌋ ∈ ℤ` for every `m`
(i.e. `c m ∈ ℤ[1/2]` and `v₂(c m) > -2m/5`). Put
`a n = ∑_{m ≤ n} c m * m! * S(n,m)`, which is `n! [x^n] G(e^x - 1)` for `G = ∑ c m y^m`.
Then every `a n` is an integer and, for every `k > 2`, `a n mod k` is eventually periodic
with period dividing `φ k` (`dyadic_periodic`).
The exponent `2/5` is sharp: `G = 1 + y^5/4` fails for `k = 4` (`sharpness`).
Special cases: integral `G` (Bala's general conjecture), and A370092.
-/
open Finset Nat

def eventually_periodic {α : Type*} (f : ℕ → α) (P : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (n + P) = f n

namespace DyadicEGF



/-- `surj n m = m! * S(n,m)`, as an alternating sum. -/
def surj (n m : ℕ) : ℤ := ∑ j ∈ range (m+1), (-1)^(j+m) * (m.choose j : ℤ) * (j:ℤ)^n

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


/-! ### The 2-adic estimate with exponent `⌈2m/5⌉ - 1` -/

/-- `dd m = ⌈2m/5⌉ - 1` (for `m ≥ 1`); the allowed 2-adic denominator exponent of `c m`. -/
def dd (m : ℕ) : ℕ := (2*m - 1)/5

theorem two_adic_gen (e n m : ℕ) (he : 2 ≤ e) (hn : 5 * e + 5 ≤ n) :
    (2:ℤ)^(e + dd m) ∣ surj (n + 2^(e-1)) m - surj n m := by
  unfold dd
  by_cases hm : 10 * e + 10 ≤ m
  · exact (pow_dvd_pow 2 (by omega)).trans
      (dvd_sub (two_pow_dvd_surj _ m) (two_pow_dvd_surj n m))
  by_cases hm3 : m = 3
  · subst hm3
    obtain ⟨r, rfl⟩ : ∃ r, e = r + 2 := ⟨e-2, by omega⟩
    have hn0 : n ≠ 0 := by omega
    rw [surj_sub, show r + 2 + (2*3-1)/5 = r + 3 by omega, show r + 2 - 1 = r + 1 by omega]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [zero_pow hn0]
    apply dvd_add
    · rw [dvd_neg]
      apply Dvd.dvd.mul_left
      apply Dvd.dvd.mul_right
      exact pow_dvd_pow 2 (by omega)
    · exact Dvd.dvd.mul_left (three_pow_sub_one r) _
  have hB : m + 1 ≤ 2 * (m/2 + 1) := by omega
  rw [surj_sub, Finset.sum_subset (Finset.range_subset_range.mpr hB) (fun j _ hj => by
      simp only [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp),
    sum_range_two_mul, Finset.sum_add_distrib]
  apply dvd_add
  · refine Finset.dvd_sum fun u _ => ?_
    apply Dvd.dvd.mul_left
    apply Dvd.dvd.mul_right
    have : (2:ℤ)^n ∣ ((2*u : ℕ) : ℤ)^n := by
      push_cast; rw [mul_pow]; exact Dvd.intro _ rfl
    exact (pow_dvd_pow 2 (by omega)).trans this
  · have hodd : ∀ u ∈ range (m/2+1), (-1:ℤ)^(2*u+1+m) * (m.choose (2*u+1) : ℤ) *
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
      exact (pow_dvd_pow 2 (show e + (2*m-1)/5 ≤ (e-1+l) + (m-(2*l+1)) by omega)).trans
        (by rw [pow_add]; exact mul_dvd_mul h1 h2)

/-! ### The general sequence -/

/-- `seq c n = ∑_{m ≤ n} c m * m! S(n,m) = n! [x^n] G(e^x-1)`. -/
def seq (c : ℕ → ℚ) (n : ℕ) : ℚ := ∑ m ∈ range (n+1), c m * surj n m

/-- The hypothesis: `c m * 2^(dd m)` is an integer for every `m`. -/
def Admissible (c : ℕ → ℚ) : Prop := ∀ m, ∃ z : ℤ, c m * 2^(dd m) = z

theorem seq_ext (c : ℕ → ℚ) (n N : ℕ) (h : n ≤ N) :
    seq c n = ∑ m ∈ range (N+1), c m * surj n m := by
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro m _ hm
  simp only [Finset.mem_range, not_lt] at hm
  rw [surj_eq_zero (by omega)]; simp

theorem dd_le (m : ℕ) : dd m ≤ m/2 := by unfold dd; omega

theorem seq_int {c : ℕ → ℚ} (hc : Admissible c) (n : ℕ) : ∃ z : ℤ, seq c n = z := by
  have : ∀ m ∈ range (n+1), ∃ z : ℤ, c m * surj n m = z := by
    intro m _
    obtain ⟨z, hz⟩ := hc m
    obtain ⟨w, hw⟩ := (pow_dvd_pow (2:ℤ) (dd_le m)).trans (two_pow_dvd_surj n m)
    refine ⟨z * w, ?_⟩
    rw [hw]; push_cast; rw [← hz]; ring
  choose! f hf using this
  exact ⟨∑ m ∈ range (n+1), f m, by unfold seq; push_cast; exact Finset.sum_congr rfl hf⟩

/-- The integer sequence. -/
noncomputable def S (c : ℕ → ℚ) (n : ℕ) : ℤ := (seq c n).num

theorem S_cast {c : ℕ → ℚ} (hc : Admissible c) (n : ℕ) : (S c n : ℚ) = seq c n := by
  obtain ⟨z, hz⟩ := seq_int hc n
  simp [S, hz]

theorem key_identity_gen {c : ℕ → ℚ} (hc : Admissible c) (n P N : ℕ) (h : n + P ≤ N) :
    ∃ z : ℕ → ℤ, 2^N * (S c (n+P) - S c n) =
      ∑ m ∈ range (N+1), z m * 2^(N - dd m) * (surj (n+P) m - surj n m) := by
  have hc0 := hc
  choose z hz using hc0
  refine ⟨z, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [S_cast hc, S_cast hc, seq_ext c (n+P) N h, seq_ext c n N (by omega),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : dd m ≤ N := by simp at hm; unfold dd; omega
  rw [← hz m, show (2:ℚ)^N = 2^(dd m) * 2^(N - dd m) by rw [← pow_add]; congr 1; omega]
  ring

theorem dvd_of_coprime_gen {c : ℕ → ℚ} (hc : Admissible c) (q : ℤ) (hq : IsCoprime q 2)
    (n P : ℕ) (h : ∀ m, q ∣ surj (n+P) m - surj n m) : q ∣ S c (n+P) - S c n := by
  obtain ⟨z, hz⟩ := key_identity_gen hc n P (n+P) le_rfl
  have : q ∣ 2^(n+P) * (S c (n+P) - S c n) := by
    rw [hz]; exact Finset.dvd_sum fun m _ => Dvd.dvd.mul_left (h m) _
  exact (hq.pow_right).dvd_of_dvd_mul_left this

theorem dvd_of_two_gen {c : ℕ → ℚ} (hc : Admissible c) (e n P : ℕ)
    (h : ∀ m, (2:ℤ)^(e + dd m) ∣ surj (n+P) m - surj n m) : (2:ℤ)^e ∣ S c (n+P) - S c n := by
  obtain ⟨z, hz⟩ := key_identity_gen hc n P (n+P) le_rfl
  have : (2:ℤ)^(n+P) * 2^e ∣ 2^(n+P) * (S c (n+P) - S c n) := by
    rw [hz]
    refine Finset.dvd_sum fun m hm => ?_
    have hm' : dd m ≤ n+P := by simp at hm; unfold dd; omega
    obtain ⟨w, hw⟩ := h m
    rw [hw]
    refine ⟨z m * w, ?_⟩
    have : (2:ℤ)^(n+P) * 2^e = 2^(n+P-dd m) * 2^(e + dd m) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]; ring
  exact (mul_dvd_mul_iff_left (by positivity)).mp this

theorem telescope_gen (f : ℕ → ℤ) (q : ℤ) (T N0 : ℕ) (h : ∀ n, N0 ≤ n → q ∣ f (n+T) - f n) :
    ∀ s n, N0 ≤ n → q ∣ f (n + T * s) - f n := by
  intro s
  induction s with
  | zero => intro n _; simp
  | succ s ih =>
    intro n hn
    have h1 := ih n hn
    have h2 := h (n + T * s) (by omega)
    have : f (n + T * (s+1)) - f n = (f (n + T * s + T) - f (n + T*s)) + (f (n + T*s) - f n) := by
      rw [show n + T * (s+1) = n + T * s + T by ring]; ring
    rw [this]; exact dvd_add h2 h1

theorem main_dvd_gen {c : ℕ → ℚ} (hc : Admissible c) (k : ℕ) (hk : 2 < k) (n : ℕ)
    (hn : 5 * k + 10 ≤ n) : (k : ℤ) ∣ S c (n + φ k) - S c n := by
  have two_pow_period : ∀ e, 2 ≤ e → ∀ n, 5 * e + 5 ≤ n → (2:ℤ)^e ∣ S c (n + 2^(e-1)) - S c n :=
    fun e he n hn => dvd_of_two_gen hc e n _ fun m => two_adic_gen e n m he hn
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  rw [← Int.natCast_dvd]
  have hφ : φ (p^e) ∣ φ k := Nat.totient_dvd_of_dvd hpe
  have he : e < k := lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.le_of_dvd (by omega) hpe)
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rcases Nat.eq_zero_or_pos e with rfl | hepos
    · simp
    push_cast
    by_cases he2 : 2 ≤ e
    · have hT : 2^(e-1) ∣ φ k := by
        have : φ (2^e) = 2^(e-1) := by
          rw [Nat.totient_prime_pow hp hepos]; simp
        rwa [this] at hφ
      obtain ⟨s, hs⟩ := hT
      rw [hs]
      exact telescope_gen (S c) _ _ (5*e+5) (fun n hn => two_pow_period e he2 n hn) s n (by omega)
    · have he1 : e = 1 := by omega
      subst he1
      obtain ⟨s, hs⟩ := (Nat.totient_even hk).two_dvd
      have h4 := telescope_gen (S c) _ _ (5*2+5) (fun n hn => two_pow_period 2 le_rfl n hn) s n
        (by omega)
      rw [hs]
      exact Dvd.dvd.trans (by norm_num) h4
  · have hcop0 : IsCoprime ((p^e : ℕ) : ℤ) ((2 : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.pow_left e ((Nat.coprime_primes hp Nat.prime_two).mpr
        (by rintro rfl; exact (Nat.not_odd_iff_even.mpr even_two) hodd))
    have hcop : IsCoprime ((p^e : ℕ) : ℤ) 2 := by exact_mod_cast hcop0
    exact dvd_of_coprime_gen hc _ hcop n (φ k) fun m => odd_prime_dvd p e (φ k) n m hp hφ (by omega)

/-- **Main theorem.** -/
theorem dyadic_periodic (c : ℕ → ℚ) (hc : ∀ m, ∃ z : ℤ, c m * 2^((2*m - 1)/5) = z) :
    (∀ n, ∃ z : ℤ, seq c n = z) ∧
    ∀ k : ℕ, 2 < k → ∃ P : ℕ, P ∣ φ k ∧
      eventually_periodic (fun n => (((seq c n).num : ℤ) : ZMod k)) P := by
  have hc' : Admissible c := hc
  refine ⟨seq_int hc', fun k hk => ⟨φ k, dvd_rfl, 5 * k + 10, fun n hn => ?_⟩⟩
  show ((S c (n + φ k) : ℤ) : ZMod k) = ((S c n : ℤ) : ZMod k)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h := main_dvd_gen hc' k hk n hn
  rw [show S c n - S c (n + φ k) = -(S c (n + φ k) - S c n) by ring]
  exact (dvd_neg).mpr h


/-! ### Link with the exponential generating function -/

section EGF
open PowerSeries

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


/-- `seq c n` is `n!` times the `n`-th coefficient of `G(e^x - 1)`, where `G` may be truncated
at any degree `N ≥ n` (terms `y^m` with `m > n` do not affect the coefficient of `x^n`). -/
theorem seq_eq_egf (c : ℕ → ℚ) (n N : ℕ) (h : n ≤ N) :
    seq c n = n ! * coeff n (∑ m ∈ range (N+1), PowerSeries.C (c m) * y^m) := by
  rw [seq_ext c n N h, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul, coeff_y_pow]
  have : (n ! : ℚ) ≠ 0 := by positivity
  field_simp

end EGF

/-! ### Sharpness: `G = y^5/4` -/

/-- Coefficients of `G(y) = y^5/4`. -/
def cS (m : ℕ) : ℚ := if m = 5 then 1/4 else 0

/-- `cS` satisfies the hypothesis with `⌈2m/5⌉` in place of `⌈2m/5⌉ - 1` ... -/
theorem cS_near (m : ℕ) : ∃ z : ℤ, cS m * 2^((2*m+4)/5) = z := by
  unfold cS; split_ifs with h5
  · subst h5; exact ⟨1, by norm_num⟩
  · exact ⟨0, by simp⟩

/-- ... but not the hypothesis of `dyadic_periodic` itself. -/
theorem cS_not_admissible : ¬ ∃ z : ℤ, cS 5 * 2^((2*5-1)/5) = z := by
  rintro ⟨z, hz⟩
  norm_num [cS] at hz
  have h2 : (2:ℤ) * z = 1 := by
    have : (2:ℚ) * z = 1 := by rw [← hz]; norm_num
    exact_mod_cast this
  omega

theorem seq_cS (n : ℕ) : seq cS n = (surj n 5 : ℚ) / 4 := by
  unfold seq
  rw [Finset.sum_eq_single 5]
  · simp [cS]; ring
  · intro m _ hm; simp [cS, hm]
  · intro h
    simp only [Finset.mem_range, not_lt] at h
    rw [surj_eq_zero (by omega)]; simp

theorem S_cS (n : ℕ) : ∃ t : ℤ, surj n 5 = 4 * t ∧ S cS n = t := by
  obtain ⟨t, ht⟩ := two_pow_dvd_surj n 5
  norm_num at ht
  refine ⟨t, ht, ?_⟩
  unfold S; rw [seq_cS, ht]; push_cast
  rw [show (4 * (t:ℚ)) / 4 = t by ring]; simp

theorem surj5_diff (n : ℕ) (hn : 1 ≤ n) :
    surj (n+2) 5 - surj n 5 = 24 * 5^n - 75 * 4^n + 80 * 3^n - 30 * 2^n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  simp [surj, Finset.sum_range_succ, Nat.choose]
  ring

theorem not_16_dvd (n : ℕ) (hn : 4 ≤ n) : ¬ (16:ℤ) ∣ surj (n+2) 5 - surj n 5 := by
  rw [surj5_diff n (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n-4, by omega⟩
  rintro ⟨w, hw⟩
  obtain ⟨r, hr⟩ : Odd ((5:ℤ)^(k+4)) := Odd.pow (by decide)
  rw [hr, pow_add (4:ℤ) k 4, pow_add (2:ℤ) k 4] at hw
  generalize (4:ℤ)^k = A at hw
  generalize (3:ℤ)^(k+4) = B at hw
  generalize (2:ℤ)^k = C at hw
  omega

/-- **Sharpness.** For `G = y^5/4` the terms are integers, but modulo `4` the sequence is not
eventually periodic with any period dividing `φ 4 = 2`. -/
theorem sharpness :
    (∀ n, ∃ z : ℤ, seq cS n = z) ∧
    ∀ P : ℕ, P ∣ φ 4 → ¬ eventually_periodic (fun n => (((seq cS n).num : ℤ) : ZMod 4)) P := by
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨t, ht, -⟩ := S_cS n
    exact ⟨t, by rw [seq_cS, ht]; push_cast; ring⟩
  intro P hP ⟨N, hN⟩
  have h4 : φ 4 = 2 := by
    rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  rw [h4] at hP
  have h2 : ∀ n, N ≤ n →
      (((seq cS (n+2)).num : ℤ) : ZMod 4) = (((seq cS n).num : ℤ) : ZMod 4) := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hP with rfl | rfl
    · intro n hn
      have a1 := hN (n+1) (by omega)
      have a2 := hN n hn
      exact a1.trans a2
    · exact hN
  have h := h2 (N+4) (by omega)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨t1, h1, e1⟩ := S_cS (N+4+2)
  obtain ⟨t0, h0, e0⟩ := S_cS (N+4)
  have h' : (4:ℤ) ∣ S cS (N+4) - S cS (N+4+2) := by exact_mod_cast h
  rw [e1, e0] at h'
  apply not_16_dvd (N+4) (by omega)
  rw [h1, h0]
  obtain ⟨w, hw⟩ := h'
  exact ⟨-w, by linarith⟩

end DyadicEGF

#print axioms DyadicEGF.dyadic_periodic
#print axioms DyadicEGF.sharpness
