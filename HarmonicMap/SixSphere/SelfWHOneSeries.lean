module

public import HarmonicMap.SixSphere.SelfWHOnePivots
public import HarmonicMap.SixSphere.SelfWHOneEliminate
import Mathlib.Tactic.Linarith

/-!
# The odd angular-degree-one series

III.4F.1, (WH4) of `main.tex`, lines 15622–15656. Index the odd
degrees by 2i + 3. Subtract 60 from each diagonal entry and a
further 10 starting at degree five before applying elimination.
-/

public section

namespace HarmonicMap

/-- The odd part of (WH4), with the extra mass above degree three separated. -/
theorem self_wh_one_series (x : ℕ → ℝ) (hx : Summable (fun i => x i ^ 2)) :
    let D := fun i => selfWHOneDiagonal (2 * i + 3)
    let b := fun i => selfWHOneCoupling (2 * i + 3)
    Summable (fun i => D i * x i ^ 2) →
    Summable (fun i => 2 * b i * x i * x (i + 1)) →
    60 * (∑' i, x i ^ 2) + 10 * (∑' i, x (i + 1) ^ 2) ≤
      (∑' i, D i * x i ^ 2) - ∑' i, 2 * b i * x i * x (i + 1) := by
  intro D b hd hb
  let R := fun i : ℕ => if i = 0 then (60 : ℝ) else 70
  let P := fun i => selfWHOnePivot (2 * i + 3)
  have hp (i : ℕ) : 0 < P i := (self_wh_one_pivots i).1
  have hstep (i : ℕ) : b i ^ 2 ≤ (D i - R i - P i) * P (i + 1) := by
    unfold P
    rw [show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by omega]
    exact (self_wh_one_pivots i).2
  have hr : Summable (fun i => R i * x i ^ 2) := by
    apply (summable_nat_add_iff 1).mp
    simpa [R] using ((summable_nat_add_iff 1).mpr hx).mul_left (70 : ℝ)
  have he : Summable (fun i => (D i - R i) * x i ^ 2) :=
    (hd.sub hr).congr fun i => (sub_mul (D i) (R i) (x i ^ 2)).symm
  have h := self_wh_one_infinite (D := fun i => D i - R i) hp hstep x hb he
  simp_rw [sub_mul] at h
  rw [hd.tsum_sub hr, hr.tsum_eq_zero_add] at h
  simp [R, tsum_mul_left] at h
  linarith only [h, hx.tsum_eq_zero_add, mul_nonneg (hp 0).le (sq_nonneg (x 0))]

end HarmonicMap
