module

public import HarmonicMap.Defs.SelfBlock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Cauchy on the rows of the two-to-three block

III.5D.2 and III.5G.2 of `main.tex`. Assign the extra half of the
last output mass on the even side only.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem oc_cauchy (even : Bool) (a b c u v w : ℝ) :
    let δ : ℝ := if even then 0.5 else 0
    let k : ℝ := if even then 2 / 3 else 1
    (a * u + b * v + c * w) ^ 2 ≤
      (a ^ 2 + b ^ 2 + k * c ^ 2) * (u ^ 2 + v ^ 2 + w ^ 2 + δ * w ^ 2) := by
  cases even
  · norm_num
    linarith only [sq_nonneg (a * v - b * u), sq_nonneg (a * w - c * u),
      sq_nonneg (b * w - c * v)]
  · norm_num
    linarith only [sq_nonneg (a * v - b * u), sq_nonneg (3 * a * w - 2 * c * u),
      sq_nonneg (3 * b * w - 2 * c * v)]

/-- Cauchy on the three output harmonics with the parity-dependent last weight. -/
theorem self_oc_row (even : Bool) (a b c : E) (y : Fin 3 → E) :
    let δ : ℝ := if even then 0.5 else 0
    let k : ℝ := if even then 2 / 3 else 1
    (⟪a, y 0⟫ + ⟪b, y 1⟫ + ⟪c, y 2⟫) ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2 + k * ‖c‖ ^ 2) * (selfBlockMass y + δ * ‖y 2‖ ^ 2) := by
  intro δ k
  have h : |⟪a, y 0⟫ + ⟪b, y 1⟫ + ⟪c, y 2⟫| ≤
      ‖a‖ * ‖y 0‖ + ‖b‖ * ‖y 1‖ + ‖c‖ * ‖y 2‖ :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
        (abs_real_inner_le_norm _ _))) (abs_real_inner_le_norm _ _))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans
    (oc_cauchy even ‖a‖ ‖b‖ ‖c‖ ‖y 0‖ ‖y 1‖ ‖y 2‖)

end HarmonicMap
