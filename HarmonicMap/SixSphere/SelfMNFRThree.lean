module

public import HarmonicMap.SixSphere.SelfMNWeak
public import HarmonicMap.SixSphere.SelfMNFactor
public import HarmonicMap.SixSphere.SelfMNQuadratic
import Mathlib.Tactic.Linarith

/-!
# The symmetric mass bound

III.7C.4 of `main.tex`. After removing the weak charge,
the remaining quadratic in g is nonnegative by (FR6).
-/

public section

namespace HarmonicMap

private theorem mn_join (p : ℝ) :
    5.27 * max (p - 0.852) 0 ≤ 3.10 * max (p ^ 2 - 0.725) 0 := by
  rcases le_total p 0.852 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [le_max_right (p ^ 2 - 0.725) 0]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [sq_nonneg (p - 0.85), le_max_left (p ^ 2 - 0.725) 0]

/-- From (FR2) to the first assertion of (FR3). -/
theorem self_mn_fr_three {p g b w t β m : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 5 / 3)
    (hb : b ≤ 0.605 * p + 0.395 * p ^ 2) (hb' : b ≤ p) (hw : 0 ≤ w) (hw' : w ≤ 1.734)
    (ht : (1 + 0.28 * p + 0.04 * p ^ 2) *
      (g + (0.05 + 0.19 * p ^ 2) + 0.08 * w) ≤ t) (ht' : t ≤ 2.71)
    (hf : 4 * β - (1.20 - 0.20 * g) * w ≤ selfMNF (p ^ 2) g)
    (h : 10.828 - 7.24 * b + (1.302 - 0.369 * b) * p ^ 2 - 5 - 4 * β +
      (0.767 - 0.246 * b) * w + (0.956 + 2.594 * b - 0.309 * p ^ 2) * g +
      (1.80 - 0.55 * b) * g ^ 2 + 11.68 * (t - g) ≤ m) :
    (4.56 + 0.70 * t) * t ≤ m := by
  have h₁ := self_mn_factor hp hp' hg hb' hw hw' ht ht'
  have h₂ := self_mn_quadratic hp hp' hg hg' hb
  unfold selfMNF at hf
  linarith only [h, hf, h₁, h₂, mn_join p]

end HarmonicMap
