module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ratio for the symmetric projection

III.5F.3 of `main.tex`, (5F.5). For the upper range of p the rational
lower endpoint 0.998p suffices in the comparison of the two weights.
-/

public section

namespace HarmonicMap

/-- The projection coefficient supplied by (G18) covers the weight in (5F.5). -/
theorem self_os_ratio {p w : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 ≤ w)
    (hw' : w ≤ 1) (h : p ^ 2 ≤ 1.003 * w ^ 2) :
    min 2.45 (3.52 - 2.14 * p) * (1 - 0.864 * w ^ 2) ≤
      (3.61 - 2.19 * w) * (1 - 0.86 * p ^ 2) := by
  have dw : 0 ≤ 1 - 0.864 * w ^ 2 := by
    linarith only [pow_le_pow_left₀ hw hw' 2]
  have dp : 0 ≤ 1 - 0.86 * p ^ 2 := by
    linarith only [pow_le_pow_left₀ hp hp' 2]
  rcases le_total p 0.5 with hl | hh
  · have h₁ : 3.15 * (1 - 0.864 * w ^ 2) ≤ 3.61 - 2.19 * w := by
      linarith only [sq_nonneg (5.4432 * w - 2.19)]
    have h₂ : 2.45 ≤ 3.15 * (1 - 0.86 * p ^ 2) := by
      linarith only [pow_le_pow_left₀ hp hl 2]
    refine (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans h₂) dw).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₁ dp
  · let q := 0.998 * p
    let t := 3.52 - 2.14 * p
    have ht : 0 ≤ t := by unfold t; linarith only [hp']
    have hq : q ≤ w := by
      unfold q
      apply (sq_le_sq₀ (by positivity) hw).mp
      linarith only [h, sq_nonneg w]
    have h₁ : t ≤ 3.61 - 2.19 * q := by
      unfold t q
      linarith only [hp']
    have h₂ : 1 - 0.864 * q ^ 2 ≤ 1 - 0.86 * p ^ 2 := by
      unfold q
      linarith only [sq_nonneg p]
    have h₃ : 0 ≤ 0.864 * t * (w + q) - 2.19 * (1 - 0.86 * p ^ 2) := by
      have h₄ : 0 ≤ 0.864 * t * (q + q) - 2.19 * (1 - 0.86 * p ^ 2) := by
        unfold t q
        linarith only [hh, mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hp')]
      linarith only [h₄, mul_le_mul_of_nonneg_left hq ht]
    refine (mul_le_mul_of_nonneg_right (show min 2.45 t ≤ t from min_le_right _ _) dw).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hq) h₃,
      mul_le_mul_of_nonneg_left h₂ ht, mul_le_mul_of_nonneg_right h₁ dp]

end HarmonicMap
