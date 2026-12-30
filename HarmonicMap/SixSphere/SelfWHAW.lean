module

public import HarmonicMap.SixSphere.SelfWHPair
public import HarmonicMap.SixSphere.SelfWHPrice
import Mathlib.Tactic.Positivity

/-!
# The angular estimate with two distinct receiving spaces

III.4E.2 of `main.tex`, (AW3). Here n is the weak degree.
The two input vectors are the raising and lowering contractions
before division by their angular factors.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Bound the full signed interaction by the two rows of (AW3) and the weak allowance. -/
theorem self_wh_aw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b Y α z : ℝ) (hR : selfWRSixR b Y ≤ 1 - 1.63 * α ^ 2)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) (n : ℕ) (hn : 3 ≤ n) (X Z V : E) :
    let r := Real.sqrt (1 - z ^ 2)
    let C := fun i => selfAWC i b Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let u := Real.sqrt ((n : ℝ) / (2 * n + 4))
    let v := Real.sqrt (((n : ℝ) + 4) / (2 * n + 4))
    |2 * r * (C (1 - (n : ℝ)) * ⟪X, V⟫ + C ((n : ℝ) + 5) * ⟪Z, V⟫)| ≤
      (if n = 3 then 4.42 * r else if n = 4 then 5.6 else 9) * ‖u⁻¹ • X‖ ^ 2 +
      (if n = 3 then (12.1 : ℝ) else if n = 4 then 11.6 else 9) * ‖v⁻¹ • Z‖ ^ 2 +
      (if n = 3 then 42 else if n = 4 then 46 else 1.5 * (n : ℝ) * (n + 4)) * ‖V‖ ^ 2 := by
  intro r C u v
  have hn' : 0 < n := lt_of_lt_of_le (by decide) hn
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  exact (self_wh_pair X Z V r (C (1 - (n : ℝ))) (C ((n : ℝ) + 5)) hu hv).trans
    (self_wh_price b Y α z hR hl hz n hn ‖u⁻¹ • X‖ ‖v⁻¹ • Z‖ ‖V‖)

end HarmonicMap
