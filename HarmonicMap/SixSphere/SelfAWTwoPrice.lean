module

public import HarmonicMap.SixSphere.SelfAWTwoDual
public import HarmonicMap.SixSphere.SelfAWTwoYoung
public import HarmonicMap.SixSphere.SelfAWTwoSubstitution
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two cubic prices for angular degree two

III.4C.3, (4C.7) of `main.tex`. Combine the dual bounds with the
Young inequalities for the two parities and the concavity
bound on the radius.
-/

public section

namespace HarmonicMap

/-- The part of the degree-two estimate coming from the three strong terms in (AW2). -/
theorem self_aw_two_price (b Y α z u w : ℝ) (hz : z ^ 2 ≤ 1) :
    let x := z ^ 2
    let r := Real.sqrt (1 - x)
    let R := selfWRSixR b Y
    let l := α ^ 2
    let c := |selfAWC (-1) b Y x|
    let d := |selfAWC 7 b Y x|
    let a := |α * z * selfAWU (-1) x|
    let e := |α * z * selfAWU 7 x|
    let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * R + (395 - 76.5 * x) * l * x
    let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * R + (417 - 134.5 * x) * l * x
    r * ((a * u + c * w) ^ 2 / 5.2 + r / 20 * (c * u + a * w) ^ 2 +
      3 * r / 44 * ((d * u + e * w) ^ 2 + (e * u + d * w) ^ 2)) ≤
      r * (qE * u ^ 2 + qO * w ^ 2) := by
  intro x r R l c d a e qE qO
  have hx := sq_nonneg z
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hz)
  have hrr : r ≤ 1 - x / 2 := by nlinarith only [hs, sq_nonneg (r - 1)]
  obtain ⟨hc, hd⟩ := self_aw_two_dual b Y x hx hz
  obtain ⟨ha, he⟩ := self_aw_two_axial α z hz
  have hR : 0 ≤ R := by unfold R selfWRSixR; positivity
  obtain ⟨hu, hw⟩ := self_aw_two_substitution (c := c) (d := d) (a := a) (e := e)
    hr hx hz hrr hR (sq_nonneg α)
    (by rwa [show c = |selfAWC (-1) b Y x| from rfl, sq_abs])
    (by rwa [show d = |selfAWC 7 b Y x| from rfl, sq_abs])
    (by unfold a; rw [sq_abs]; exact ha)
    (by unfold e; rw [sq_abs]; exact he)
  refine mul_le_mul_of_nonneg_left ?_ hr
  exact (self_aw_two_young (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hr).trans
    (add_le_add (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hw (sq_nonneg _)))

end HarmonicMap
