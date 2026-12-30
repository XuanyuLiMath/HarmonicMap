module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflected pairings for strong angular degrees zero and two

III.4F.2–3 of `main.tex`, (WH6) and (WH9)–(WH10). The two
strong contractions have opposite shifts by the same low
quadratic profile.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem wh_low_pair (P a : ℝ) (D d V v : H) :
    let E := (2 : ℝ)⁻¹ • (V - v)
    let O := (2 : ℝ)⁻¹ • (V + v)
    ((P - a) * ⟪D, V⟫ + (P + a) * ⟪d, v⟫) / 2 =
      ⟪P • O - a • E, (2 : ℝ)⁻¹ • (D + d)⟫ +
      ⟪P • E - a • O, (2 : ℝ)⁻¹ • (D - d)⟫ := by
  dsimp only
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm V D, real_inner_comm v d]
  ring

/-- Reflection separates the two low sources from the four strong residual pairings. -/
theorem self_wh_low_split (P Q A B l r : ℝ) (D d Z z V v W : H) :
    let E := (2 : ℝ)⁻¹ • (V - v)
    let O := (2 : ℝ)⁻¹ • (V + v)
    let f := Real.sqrt 6 • ((2 : ℝ)⁻¹ • (D + d) - W)
    let g := Real.sqrt 6 • ((2 : ℝ)⁻¹ • (D - d))
    let U := (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z + z) + W)
    let T := (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z - z))
    let X := P • O - (l * A) • E
    let Y := P • E - (l * A) • O
    let I := Q • O - (l * B) • E
    let K := Q • E - (l * B) • O
    r * (((P - l * A) * ⟪D, V⟫ + (Q - l * B) * ⟪Z, V⟫) +
        ((P + l * A) * ⟪d, v⟫ + (Q + l * B) * ⟪z, v⟫)) =
      2 * r / Real.sqrt 6 * (⟪X, f⟫ + ⟪Y, g⟫ + Real.sqrt 5 * (⟪I, U⟫ + ⟪K, T⟫)) +
        2 * l * r * (B - A) * ⟪E, W⟫ + 2 * r * (P - Q) * ⟪O, W⟫ := by
  intro E O f g U T X Y I K
  have hf : ⟪X, f⟫ + ⟪Y, g⟫ = Real.sqrt 6 *
      (((P - l * A) * ⟪D, V⟫ + (P + l * A) * ⟪d, v⟫) / 2 - ⟪X, W⟫) := by
    unfold f g
    rw [real_inner_smul_right, real_inner_smul_right Y, inner_sub_right,
      wh_low_pair P (l * A) D d V v]
    ring
  have hu : ⟪I, U⟫ + ⟪K, T⟫ = (Real.sqrt 6 / Real.sqrt 5) *
      (((Q - l * B) * ⟪Z, V⟫ + (Q + l * B) * ⟪z, v⟫) / 2 + ⟪I, W⟫) := by
    unfold U T
    rw [real_inner_smul_right, real_inner_smul_right K, inner_add_right,
      wh_low_pair Q (l * B) Z z V v]
    ring
  rw [hf, hu, ← mul_assoc (Real.sqrt 5), mul_div_cancel₀ _ (by positivity : Real.sqrt 5 ≠ 0),
    ← mul_add (Real.sqrt 6), ← mul_assoc (2 * r / Real.sqrt 6),
    div_mul_cancel₀ _ (by positivity : Real.sqrt 6 ≠ 0)]
  unfold X I
  simp only [inner_sub_left, real_inner_smul_left]
  ring

end HarmonicMap
