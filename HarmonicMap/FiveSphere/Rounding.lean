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

/-- `sqrtUp n ≥ √n`: one Newton step, rounded up, stays above the root. -/
theorem sqrt_le_sqrtUp (n : ℕ) : √(n : ℝ) ≤ sqrtUp n := by
  sorry

theorem sqrtUp_pos (n : ℕ) : 0 < sqrtUp n := by
  sorry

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

/-- The four rows: `boxCoeff` bounds `A_τ(N₀)` from above for `τ = 0, 1/2, 9/8, 2`, that is
`z = 0, 1, 3/2, 2`. -/
theorem gramCoeff_le_boxCoeff {N : ℕ} {N₀ : ℝ} (h0 : 0 < N₀) (hN : boxUnit * N₀ ≤ N) :
    boxUnit * gramCoeff 0 N₀ ≤ boxCoeff0 N ∧ boxUnit * gramCoeff 1 N₀ ≤ boxCoeff1 N ∧
      boxUnit * gramCoeff (3 / 2) N₀ ≤ boxCoeff2 N ∧ boxUnit * gramCoeff 2 N₀ ≤ boxCoeff3 N := by
  sorry

/-- **One row of the box test.** If the expense is affine, `κ x + μ` at `x = boxUnit · r`, and is
bounded by `da`, `db` at the two ends of the interval, and if `i (1 + r) - expense ≤ A S`, then the
row is a lower bound for `S`. -/
theorem FiveRow.bound_le {R : FiveRow} {X : FiveBox} {i : ℕ} {x κ μ A S : ℝ}
    (ha : (X.a : ℝ) ≤ x) (hb : x ≤ X.b) (hA : 0 < A) (hS : 0 ≤ S) (hc : boxUnit * A ≤ R.c)
    (hda : κ * X.a + μ ≤ R.da) (hdb : κ * X.b + μ ≤ R.db)
    (h : (i : ℝ) * (boxUnit + x) - (κ * x + μ) ≤ boxUnit * A * S) :
    (R.bound X i : ℝ) ≤ boxUnit * S := by
  sorry

end HarmonicMap
