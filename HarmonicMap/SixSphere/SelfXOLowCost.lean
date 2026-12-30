module

public import HarmonicMap.SixSphere.SelfXOLowMixed
public import HarmonicMap.SixSphere.SelfXOCubicPrice
public import HarmonicMap.SixSphere.SelfXOLowBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total cost of the unresolved low products

III.4D.3 of `main.tex`, (4D.1)–(4D.2). The same weak moment is
used twice, with costs 8 and 6. The diagonal term for the
odd cubic includes the part reserved for the two strong moments.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Combine the two pairings in (4D.1) with their signed coefficients. -/
theorem self_xo_low_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b v H o : E) (β Y : ℝ) {α I F W O : ℝ} (hl : α ^ 2 ≤ 0.10)
    (hf : 0 ≤ F) (hf' : 36 * F < 0.147) (hw : 0 ≤ W) (ho : W ≤ O)
    (hi : I ^ 2 ≤ F * W) (hh : ‖H‖ ^ 2 ≤ 4 / 693 * ‖o‖ ^ 2) :
    let R := selfWRSixR β Y
    let y := Y / 10
    let m := β + 95 * (y - 0.2 * β)
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let k := 62.5 * (2.175 * β - 1.5 * y)
    0 ≤ 2 * α * m * I + α * ⟪H, (5.25 * m) • b + k • j⟫ + 14 * y ^ 2 +
      α ^ 2 * R / (693 * 0.84) * (3.1 * ‖b‖ + 255 * ‖v‖) ^ 2 +
      15.25 * α ^ 2 * R * F + 0.09 * O + 2 * W + (0.84 + 0.38 * σ) * ‖o‖ ^ 2 := by
  intro R y m j σ k
  have hr : 0 ≤ R := by unfold R selfWRSixR; positivity
  have hs : 12 * ‖b‖ ^ 2 ≤ σ := le_add_of_nonneg_right (by positivity)
  let c := 5.25 * m + 0.74 * k - 429.375 * y
  let d := -4.25 * k
  have hm : (m - 38 * y) ^ 2 ≤ 30.5 * R ∧ |c| ≤ 3.1 * Real.sqrt R ∧
      |d| ≤ 255 * Real.sqrt R := self_xo_low_bracket β Y
  have h₁ := self_xo_low_mixed hl hr hm.1 hf hf' hw ho hi
  have h₂ := self_xo_cubic_reserve hl y b H o hh hs
  have h₃ := self_xo_cubic_rest hr hm.2.1 hm.2.2 α b v H o hh
  have he : ⟪H, (5.25 * m) • b + k • j⟫ =
      429.375 * y * ⟪H, b⟫ + ⟪H, c • b + d • v⟫ := by
    simp only [j, c, d, inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  rw [he]
  linarith only [h₁, h₂, h₃]

end HarmonicMap
