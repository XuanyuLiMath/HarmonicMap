module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Ranges of the two columns in (FR1)

III.7C.4 of `main.tex`. The upper tangents of both fractions at
g = 5/3 and the lower chord for the first fraction reduce the two
endpoint comparisons to affine inequalities.
-/

public section

namespace HarmonicMap

/-- Bounds needed for the chord and endpoint comparisons in the trace-free row. -/
theorem self_mm_range {g ν : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hν : 0 ≤ ν)
    (hν' : ν ≤ g / (4 + 112 * g)) (hν₀ : g / (112 * g + 29.2) ≤ ν) :
    let x := g / (244 + 60 * g)
    let z := g / (188 + 60 * g)
    let D := 32.4 + 2337 * ν - 972 * x + 1258 * z
    0 ≤ x ∧ x ≤ z ∧ x ≤ 0.838 * z ∧ 1.5 * x ≤ ν ∧ 32.4 ≤ D ∧ D ≤ 55.5 ∧
      0 ≤ 1.68 + 0.48 * g - 355 * x - 117 * z := by
  intro x z D
  have hx : 0 < 244 + 60 * g := by linarith
  have hz : 0 < 188 + 60 * g := by linarith
  have hx₀ : 0 ≤ x := div_nonneg hg hx.le
  have hxz : x ≤ z := div_le_div_of_nonneg_left hg hz (by linarith)
  have hν₁ : ν ≤ 5 / 572 := by
    refine hν'.trans ((div_le_iff₀ (by linarith : 0 < 4 + 112 * g)).2 ?_)
    linarith only [hg']
  have hxl : g / 344 ≤ x := div_le_div_of_nonneg_left hg hx (by linarith)
  have hxu : x ≤ (244 * g + 500 / 3) / 344 ^ 2 := by
    apply (div_le_iff₀ hx).2
    linarith only [sq_nonneg (3 * g - 5)]
  have hzu : z ≤ (188 * g + 500 / 3) / 288 ^ 2 := by
    apply (div_le_iff₀ hz).2
    linarith only [sq_nonneg (3 * g - 5)]
  refine ⟨hx₀, hxz, ?_, ?_, ?_, ?_, ?_⟩
  · unfold x z
    rw [← mul_div_assoc, div_le_div_iff₀ hx hz]
    linarith only [hg, mul_le_mul_of_nonneg_left hg' hg]
  · refine le_trans ?_ hν₀
    unfold x
    rw [← mul_div_assoc, div_le_div_iff₀ hx (by linarith : 0 < 112 * g + 29.2)]
    linarith only [hg, mul_le_mul_of_nonneg_left hg' hg]
  · unfold D
    linarith only [hν, hx₀, hxz]
  · unfold D
    linarith only [hν₁, hxl, hzu, hg']
  · linarith only [hxu, hzu, hg']

end HarmonicMap
