module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Weak radial potentials in the trial form

III.4A.1, `main.tex` lines 13640–13664. Use the coefficients of (W7)
from III.2A.3 to bound the weak potential and the radial coupling.
-/

public section

namespace HarmonicMap

/-- Estimate (4A.1) and the uniform upper bound on U₀. -/
theorem self_wr_potential (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let x := 1 - s
    let a : ℝ := 0.68
    let d : ℝ := 1.69
    let c := d ^ 2 / 11
    let C₀ := 4 * d ^ 2 - 2.25 * a ^ 2 - c
    let κ := 1 + 0.10 * x
    let J₀ := s * (5.25 * κ ^ 2 - 4 * 0.10 * x * κ + 4 * 0.10 ^ 2 * x * s)
    let A := 5 / 4 * C₀ + 1.14 * (1 - 7 * x)
    let D₀ := r * (39.6812 - 9.8865 * x)
    let U₀ := 26.25 * κ + 10 * 0.10 * s + 5 * 2.25 * a * 0.10 / (4 + 0.10)
    let V := -5 * A - 6.25 * c - D₀ + 5 * J₀ - 21 * κ ^ 2 + 22.5 * a * κ
    (-89.74 + 42.45 * x ≤ V) ∧ U₀ < 29.062 := by
  intro s x a d c C₀ κ J₀ A D₀ U₀ V
  constructor
  · have hq : 0 ≤ 8.0012 - 25.316 * r + 20.454 * r ^ 2 := by
      linarith only [sq_nonneg (20.454 * r - 12.658)]
    have hb : 0 ≤ 8.0012 - 21.7935 * r + 13.409 * r ^ 2 +
        3.5225 * r ^ 3 + 0.1375 * r ^ 4 + 0.1375 * r ^ 5 := by
      linarith only [hq, mul_nonneg hr (sq_nonneg (1 - r)), pow_nonneg hr 4, pow_nonneg hr 5]
    unfold V A C₀ c d a D₀ J₀ κ x s
    linarith only [mul_nonneg (sub_nonneg.mpr hr') hb]
  · unfold U₀ κ a x s
    linarith only [sq_nonneg r]

end HarmonicMap
