module

public import HarmonicMap.Defs.SelfWRBand
import HarmonicMap.SixSphere.SelfWREvenPivot
import HarmonicMap.SixSphere.SelfWRChain
import HarmonicMap.SixSphere.SelfZonalBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite even rows of the weak radial form

III.4A.2, `main.tex` lines 13708–13778. The projection square modifies
degrees two and four. Subtracting 28.9 in every row also shifts the
constant and degree-two terms, which we retain explicitly.
-/

open Finset

public section

namespace HarmonicMap

private theorem wr_even_square_sum (F : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m) :
    (∑ i ∈ range m, ((selfWREvenD (2 * i + 2) - (if 4 ≤ 2 * i + 2 then 18.9 else 0)) *
        F (2 * i + 2) ^ 2 - 2 * selfWREvenB (2 * i + 2) * F (2 * i + 2) * F (2 * i + 2 + 2))) =
      (∑ i ∈ range m, selfWRBand 6.3536 42.45 0.7789 118.64 F (2 * i + 2)) +
        28.9 * F 2 ^ 2 + 1.14 / 14 * (112 / 11 * F 2 - 18 * selfWRC 2 * F 4) ^ 2 := by
  refine Nat.le_induction ?_ ?_ m hm
  · norm_num [sum_range_succ, selfWREvenD, selfWREvenB, selfWRBand]
    ring
  · intro k hk ih
    have hj : 4 < 2 * k + 2 := by omega
    have h₂ : 2 * k + 2 ≠ 2 := by omega
    rw [sum_range_succ, sum_range_succ, ih, selfWREvenD, selfWREvenB,
      ite_eq_left hj.le, ite_eq_left hj.le, ite_eq_right h₂, ite_eq_right h₂,
      ite_eq_right hj.ne', selfWRBand]
    ring

private theorem wr_even_constant (F : ℕ → ℝ) :
    -83.68 * F 0 ^ 2 + 84.9 * selfWRC 0 * F 0 * F 2 - 28.9 * F 0 ^ 2 ≤
      selfWRBand 6.3536 42.45 0.7789 118.64 F 0 := by
  have hm : selfZonalM 0 = 1 / 7 := by
    norm_num [selfZonalM, selfZonalLower, self_zonal_c_sq]
  norm_num [selfWRBand, selfZonalT, selfWRLambda, hm]
  linarith only [sq_nonneg (F 0)]

/-- The even chain from degree two, with the terminal pivot and the constant row. -/
theorem self_wr_even_rows (F : ℕ → ℝ) (n : ℕ) (hn : 3 ≤ n) :
    -83.68 * F 0 ^ 2 + 84.9 * selfWRC 0 * F 0 * F 2 + 3.75 * F 2 ^ 2 -
        28.9 * (F 0 ^ 2 + F 2 ^ 2) ≤
      (∑ i ∈ range n, selfWRBand 6.3536 42.45 0.7789 118.64 F (2 * i)) +
        selfWREvenP (2 * n) * F (2 * n) ^ 2 +
        1.14 / 14 * (112 / 11 * F 2 - 18 * selfWRC 2 * F 4) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let j (i : ℕ) := 2 * i + 2
  let D (i : ℕ) := selfWREvenD (j i) - (if 4 ≤ j i then 18.9 else 0)
  have hp (i : ℕ) := self_wr_even_pivot (j i) (by unfold j; omega)
    (show Even (j i) from ⟨i + 1, by unfold j; omega⟩)
  have hc : 3.75 * F 2 ^ 2 ≤
      (∑ i ∈ range m, selfWRBand 6.3536 42.45 0.7789 118.64 F (2 * i + 2)) +
        28.9 * F 2 ^ 2 + 1.14 / 14 * (112 / 11 * F 2 - 18 * selfWRC 2 * F 4) ^ 2 +
        selfWREvenP (2 * m + 2) * F (2 * m + 2) ^ 2 := by
    rw [← wr_even_square_sum F m (by omega)]
    have h := self_wr_chain D (fun i => selfWREvenB (j i)) (fun i => selfWREvenP (j i))
      (fun i => F (j i)) (fun i => (hp (i + 1)).1) (fun i => le_sub_iff_add_le.mpr (hp i).2) m
    refine le_trans ?_ h
    exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
      mul_nonneg (hp (i + 1)).1.le (sq_nonneg _))
  rw [sum_range_succ']
  simp only [Nat.mul_succ, Nat.mul_zero]
  linarith only [hc, wr_even_constant F]

end HarmonicMap
