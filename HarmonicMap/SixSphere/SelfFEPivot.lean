module

public import HarmonicMap.Defs.SelfFE
import HarmonicMap.SixSphere.SelfXOPrices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# One step of the high even recurrence

III.5C.2 of `main.tex`. Use the Schur bound in a form valid also for
negative lower estimates at the two smallest knots.
-/

public section

namespace HarmonicMap

private theorem fe_complete {w a b p g : ℝ} (hd : 0 < w * a ^ 2 + p)
    (hg : g * (w * a ^ 2 + p) ≤ w * b ^ 2 * p) (x y : ℝ) :
    g * y ^ 2 ≤ w * (a * x - b * y) ^ 2 + p * x ^ 2 := by
  have h : (2 * w * a * b) ^ 2 ≤ 4 * (w * a ^ 2 + p) * ((w * b ^ 2 - g) * 1) := by
    linarith only [hg]
  linarith only [self_xo_complete hd h x y]

/-- A single pivot, with scalar inputs given by the two successive lower bounds. -/
theorem self_fe_pivot (j : ℕ) (hj : 8 ≤ j) (d g h : ℝ) (f : ℕ → ℝ) :
    let a := ((j + 3 : ℝ) * (j + 4)) / ((2 * j + 3) * (2 * j + 5))
    let b := ((j : ℝ) * (j - 1 : ℝ)) / ((2 * j + 1) * (2 * j + 3))
    let p := d * ((j : ℝ) * (j + 5)) - 4.4 + h
    let w := selfFEWeight j
    0 < w * a + p → g * (w * a + p) ≤ w * b * p →
    g * f (j - 2) ^ 2 ≤ selfFERow d f j + h * f j ^ 2 := by
  intro a b p w hd hg
  have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
  have ha : (selfZonalA j) ^ 2 = a := Real.sq_sqrt (by positivity)
  have hb : (selfZonalD j) ^ 2 = b := by
    have hpos : 0 < (j : ℝ) - 1 := by linarith
    exact Real.sq_sqrt (by positivity)
  rw [← ha] at hd
  rw [← ha, ← hb] at hg
  have ht := fe_complete hd hg (f j) (f (j - 2))
  unfold selfFERow selfZonalH
  unfold p w at ht
  linarith only [ht]

end HarmonicMap
