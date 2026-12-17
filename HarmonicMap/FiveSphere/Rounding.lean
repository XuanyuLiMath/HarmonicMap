module

public import HarmonicMap.Defs.FiveSphereBox
public import HarmonicMap.Defs.FiveSphereData
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Rounding facts for the five-sphere box check

Each natural-number operation of `HarmonicMap.Defs.FiveSphereBox` is a bound in the direction in
which it is used (`main.tex` lines 680–687).
-/

@[expose] public section

namespace HarmonicMap

theorem boxUnit_pos : (0 : ℝ) < boxUnit := by norm_num [boxUnit]

/-- `ceilDiv` is an upper bound for the quotient. -/
theorem div_le_ceilDiv (x : ℕ) {y : ℕ} (hy : 0 < y) : (x : ℝ) / y ≤ ceilDiv x y := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rw [div_le_iff₀ hy']
  have h := Nat.lt_mul_div_succ (x + y - 1) hy
  have h2 : x ≤ ceilDiv x y * y := by
    unfold ceilDiv
    rw [Nat.mul_comm]
    have h3 : y * ((x + y - 1) / y + 1) = y * ((x + y - 1) / y) + y := by ring
    omega
  exact_mod_cast h2

/-- A quotient of natural numbers is at most the real quotient. -/
theorem natDiv_le_div (x y : ℕ) : ((x / y : ℕ) : ℝ) ≤ (x : ℝ) / y := Nat.cast_div_le

/-- Every Newton step, rounded up, stays above the root. -/
theorem newtonSqrt_ge (n : ℕ) : ∀ (k x : ℕ), 0 < x → √(n : ℝ) ≤ x →
    0 < newtonSqrt n k x ∧ √(n : ℝ) ≤ newtonSqrt n k x := by
  intro k
  induction k with
  | zero => intro x hx h; exact ⟨hx, h⟩
  | succ k ih =>
    intro x hx h
    refine ih _ (Nat.succ_pos _) ?_
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    -- `(x + n / x) / 2 ≥ √n` and both divisions lose less than one
    have h1 : √(n : ℝ) ≤ (x + n / x) / 2 := by
      have h2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
      have h3 : (n : ℝ) / x * x = n := div_mul_cancel₀ _ hx'.ne'
      have h4 : 0 ≤ (n : ℝ) / x := by positivity
      nlinarith [sq_nonneg ((x : ℝ) - √(n : ℝ)), sq_nonneg ((x : ℝ) - n / x),
        Real.sqrt_nonneg (n : ℝ), sq_nonneg ((x : ℝ) + n / x - 2 * √(n : ℝ))]
    have h5 : (n : ℝ) / x < (n / x : ℕ) + 1 := by
      rw [div_lt_iff₀ hx']
      have := Nat.lt_mul_div_succ n hx
      have h6 : n < (n / x + 1) * x := by rw [Nat.mul_comm]; exact this
      exact_mod_cast h6
    have h7 : ((x + n / x : ℕ) : ℝ) / 2 ≤ ((x + n / x) / 2 : ℕ) + 1 / 2 := by
      have h8 : x + n / x ≤ 2 * ((x + n / x) / 2) + 1 := by omega
      have h9 : ((x + n / x : ℕ) : ℝ) ≤ 2 * ((x + n / x) / 2 : ℕ) + 1 := by exact_mod_cast h8
      linarith
    push_cast at h7 ⊢
    linarith

/-- The starting value of `sqrtUp` is at least the root, and so is the result. -/
theorem sqrtUp_aux (n : ℕ) : 0 < sqrtUp n ∧ √(n : ℝ) ≤ sqrtUp n := by
  refine newtonSqrt_ge n 6 _ (by positivity) ?_
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : Nat.log2 n + 1 ≤ 2 * (Nat.log2 n / 2 + 1) := by omega
  have h3 : n ≤ (2 ^ (Nat.log2 n / 2 + 1)) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm (Nat.log2 n / 2 + 1) 2]
    exact h1.le.trans (Nat.pow_le_pow_right two_pos h2)
  exact_mod_cast h3

/-- `sqrtUp n ≥ √n`: one Newton step, rounded up, stays above the root. -/
theorem sqrt_le_sqrtUp (n : ℕ) : √(n : ℝ) ≤ sqrtUp n := by
  exact (sqrtUp_aux n).2

theorem sqrtUp_pos (n : ℕ) : 0 < sqrtUp n := by
  exact (sqrtUp_aux n).1

/-- `rootHi x ≥ boxUnit √(x / boxUnit)`. -/
theorem le_rootHi (x : ℕ) : √((x : ℝ) * boxUnit) ≤ rootHi x := by
  have := sqrt_le_sqrtUp (x * boxUnit)
  rwa [Nat.cast_mul] at this

/-- `rootLo x ≤ boxUnit √(x / boxUnit)`. -/
theorem rootLo_le (x : ℕ) : (rootLo x : ℝ) ≤ √((x : ℝ) * boxUnit) := by
  have h1 := le_rootHi x
  have h0 : (0 : ℝ) < rootHi x := by exact_mod_cast sqrtUp_pos _
  refine (natDiv_le_div _ _).trans ?_
  rw [div_le_iff₀ (by exact_mod_cast sqrtUp_pos _), Nat.cast_mul]
  have h2 : (x : ℝ) * boxUnit = √((x : ℝ) * boxUnit) * √((x : ℝ) * boxUnit) :=
    (Real.mul_self_sqrt (by positivity)).symm
  calc (x : ℝ) * boxUnit = √((x : ℝ) * boxUnit) * √((x : ℝ) * boxUnit) := h2
    _ ≤ √((x : ℝ) * boxUnit) * rootHi x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)

/-- A truncated difference is at most any nonnegative number that bounds the real difference. -/
theorem natSub_le {x y : ℕ} {s : ℝ} (hs : 0 ≤ s) (h : (x : ℝ) - y ≤ s) :
    ((x - y : ℕ) : ℝ) ≤ s := by
  rcases le_total y x with hxy | hxy
  · rwa [Nat.cast_sub hxy]
  · rwa [Nat.sub_eq_zero_of_le hxy, Nat.cast_zero]

/-- A truncated difference is at least the real difference. -/
theorem sub_le_natSub (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  rcases le_total y x with hxy | hxy
  · rw [Nat.cast_sub hxy]
  · rw [Nat.sub_eq_zero_of_le hxy, Nat.cast_zero, sub_nonpos]
    exact_mod_cast hxy

/-- A coefficient `A - B / N₀` rounded up, as in `boxCoeff0`, …, `boxCoeff3`. -/
theorem boxCoeff_aux {N : ℕ} {N₀ A B : ℝ} {m m' k k' c : ℕ} (h0 : 0 < N₀) (hN : boxUnit * N₀ ≤ N)
    (hm' : 0 < m') (hk' : 0 < k') (hA : A = m / m') (hB : B = k / k')
    (hc : c = ceilDiv (m * boxUnit) m' - k * boxUnit * boxUnit / (k' * N)) :
    boxUnit * (A - B / N₀) ≤ c := by
  have hu := boxUnit_pos
  have hm'' : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hk'' : (0 : ℝ) < k' := by exact_mod_cast hk'
  have hN' : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  rw [hc]
  refine le_trans ?_ (sub_le_natSub _ _)
  have h1 := div_le_ceilDiv (m * boxUnit) hm'
  have h2 := natDiv_le_div (k * boxUnit * boxUnit) (k' * N)
  have h3 : ((k * boxUnit * boxUnit : ℕ) : ℝ) / ((k' * N : ℕ) : ℝ) ≤ boxUnit * (B / N₀) := by
    push_cast
    rw [hB, div_le_iff₀ (by positivity)]
    have h4 : (boxUnit : ℝ) * (k / k' / N₀) * (k' * N) = k * boxUnit * (N / N₀) := by
      field_simp
    rw [h4]
    have h5 : (boxUnit : ℝ) ≤ N / N₀ := by rwa [le_div_iff₀ h0]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have h6 : boxUnit * A = ((m * boxUnit : ℕ) : ℝ) / m' := by
    rw [hA]
    push_cast
    ring
  rw [mul_sub, h6]
  linarith

/-- The four rows: `boxCoeff` bounds `A_τ(N₀)` from above for `τ = 0, 1/2, 9/8, 2`, that is
`z = 0, 1, 3/2, 2`. -/
theorem gramCoeff_le_boxCoeff {N : ℕ} {N₀ : ℝ} (h0 : 0 < N₀) (hN : boxUnit * N₀ ≤ N) :
    boxUnit * gramCoeff 0 N₀ ≤ boxCoeff0 N ∧ boxUnit * gramCoeff 1 N₀ ≤ boxCoeff1 N ∧
      boxUnit * gramCoeff (3 / 2) N₀ ≤ boxCoeff2 N ∧ boxUnit * gramCoeff 2 N₀ ≤ boxCoeff3 N := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (boxCoeff_aux (A := 11 / 6) (B := 25 / 18) (m := 11) (m' := 6)
      (k := 25) (k' := 18) h0 hN (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl)
    unfold gramCoeff
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) (boxCoeff_aux (A := 9 / 4) (B := 50 / 9) (m := 9) (m' := 4)
      (k := 50) (k' := 9) h0 hN (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl)
    unfold gramCoeff
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) (boxCoeff_aux (A := 133 / 48) (B := 625 / 72) (m := 133)
      (m' := 48) (k := 625) (k' := 72) h0 hN (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) rfl)
    unfold gramCoeff
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) (boxCoeff_aux (A := 7 / 2) (B := 25 / 2) (m := 7) (m' := 2)
      (k := 25) (k' := 2) h0 hN (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rfl)
    unfold gramCoeff
    field_simp
    ring

/-- **One row of the box test.** If the expense is affine, `κ x + μ` at `x = boxUnit · r`, and is
bounded by `da`, `db` at the two ends of the interval, and if `i (1 + r) - expense ≤ A S`, then the
row is a lower bound for `S`. -/
theorem FiveRow.bound_le {R : FiveRow} {X : FiveBox} {i : ℕ} {x κ μ A S : ℝ}
    (ha : (X.a : ℝ) ≤ x) (hb : x ≤ X.b) (hA : 0 < A) (hS : 0 ≤ S) (hc : boxUnit * A ≤ R.c)
    (hda : κ * X.a + μ ≤ R.da) (hdb : κ * X.b + μ ≤ R.db)
    (h : (i : ℝ) * (boxUnit + x) - (κ * x + μ) ≤ boxUnit * A * S) :
    (R.bound X i : ℝ) ≤ boxUnit * S := by
  have hu := boxUnit_pos
  have hc0 : (0 : ℝ) < R.c := lt_of_lt_of_le (by positivity) hc
  have hT : 0 ≤ boxUnit * A * S := by positivity
  -- one of the two ends is at most the value at `x`
  have hmin : ((min (i * (boxUnit + X.a) - R.da) (i * (boxUnit + X.b) - R.db) : ℕ) : ℝ)
      ≤ boxUnit * A * S := by
    rw [Nat.cast_min]
    rcases le_total 0 ((i : ℝ) - κ) with hs | hs
    · refine (min_le_left _ _).trans (natSub_le hT ?_)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left ha hs]
    · refine (min_le_right _ _).trans (natSub_le hT ?_)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr hs)]
  refine (natDiv_le_div _ _).trans ?_
  rw [div_le_iff₀ hc0, Nat.cast_mul]
  calc ((min (i * (boxUnit + X.a) - R.da) (i * (boxUnit + X.b) - R.db) : ℕ) : ℝ) * boxUnit
      ≤ boxUnit * A * S * boxUnit := mul_le_mul_of_nonneg_right hmin hu.le
    _ = boxUnit * S * (boxUnit * A) := by ring
    _ ≤ boxUnit * S * R.c := mul_le_mul_of_nonneg_left hc (by positivity)

end HarmonicMap
