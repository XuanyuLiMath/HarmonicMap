module

public import HarmonicMap.SixSphere.SelfFOAffine
public import HarmonicMap.SixSphere.SelfFOKnots
public import HarmonicMap.SixSphere.SelfFOInterpolate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The finite odd average estimate

III.5D.4 of `main.tex`. The first five rows suffice after reserving
the tail, which is nonnegative at every nonnegative g.
-/

public section

namespace HarmonicMap

/-- Nonnegativity of the five low rows over the full parameter domain. -/
theorem self_fo_finite {x g : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hg : 0 ≤ g)
    (F : ℕ → ℝ) (hf : F 1 = 0) : 0 ≤ selfFOForm x g (selfXOQ g + selfFOH g) F := by
  obtain ⟨c, k, m, q, hq, hm, he⟩ := self_fo_affine F
  have h (a b : ℝ) (hh : 0 ≤ selfFOForm 0 a b F ∧ 0 ≤ selfFOForm 1 a b F) :
      0 ≤ c + k * x + m * a - b * q := by
    rw [he, he] at hh
    linarith only [mul_nonneg (sub_nonneg.mpr hx') hh.1, mul_nonneg hx hh.2]
  rw [he]
  exact self_fo_interpolate hg (c + k * x) m q hq hm
    (h 0 1.2 (self_fo_knot_0 F hf))
    (h 0.08 4.87 (self_fo_knot_1 F hf))
    (h 0.125 6.35 (self_fo_knot_2 F hf))
    (h 0.20 8.473 (self_fo_knot_3 F hf))
    (h 0.40 12.8 (self_fo_knot_4 F hf))
    (h 0.60 16.6 (self_fo_knot_5 F hf))
    (h 1 23.4 (self_fo_knot_6 F hf))

/-- Each row starting at degree thirteen is separately nonnegative. -/
theorem self_fo_tail {x g : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hg : 0 ≤ g)
    (F : ℕ → ℝ) {j : ℕ} (hj : 13 ≤ j) :
    0 ≤ selfFORow x g (selfXOQ g + selfFOH g) F j := by
  have hj' : 13 ≤ (j : ℝ) := by exact_mod_cast hj
  have hw : 490 ≤ selfFOWeight j := by
    rw [selfFOWeight, ite_eq_right (by omega), ite_eq_right (by omega)]
    linarith only [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j : ℝ) + 18 by positivity)]
  have ha : 0 ≤ selfFOA x j := by
    unfold selfFOA
    linarith only [hj', hx', sq_nonneg (j : ℝ)]
  have hb : 0 ≤ (0.03 * 490 - 2.522) + 490 * g - (selfXOQ g + selfFOH g) * 1 := by
    apply self_fo_interpolate hg <;> norm_num
  have hc : 0 ≤ selfFOC x g (selfXOQ g + selfFOH g) j := by
    rw [selfFOC, ite_eq_right (by omega)]
    linarith only [hb, hx, mul_le_mul_of_nonneg_left hw
      (show 0 ≤ g + 0.03 + 0.075 * x by positivity)]
  exact add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hc (sq_nonneg _))

end HarmonicMap
