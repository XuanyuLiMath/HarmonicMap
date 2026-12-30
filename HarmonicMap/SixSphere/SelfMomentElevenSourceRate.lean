module

public import HarmonicMap.SixSphere.SelfMomentElevenTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# The mean and cubic source terms in the angular quadratic

III.3E.6, `main.tex` lines 13530–13542. Group the strong directions
in the two orthogonal contributions from (M.2) before estimating
their norms for the coefficient F₂ in (M.11).
-/

public section

namespace HarmonicMap

/-- The two source norms with the common squared norm factor cleared. -/
theorem self_moment_eleven_source_rate (b v : Fin 6 → ℝ) {a : ℝ}
    (ha : 3.62 ≤ a) (ha' : a ≤ 3.77) :
    let X := Real.sqrt (∑ i, b i ^ 2)
    let V := Real.sqrt (∑ i, v i ^ 2)
    let t := fun i => 0.6 * b i + 8 * v i
    let μ := fun i => v i - 0.2 * b i
    7 * ((∑ i, (a * t i - 36 * μ i) ^ 2) + 3 * ∑ i, (a * t i - 224 / 9 * μ i) ^ 2) ≤
      63 / 2 * (7.43 * X + 5.5 * V) ^ 2 := by
  intro X V t μ
  have hx : 0 ≤ X := Real.sqrt_nonneg _
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  have h₁ : Real.sqrt (∑ i, (a * t i - 36 * μ i) ^ 2) ≤ 9.47 * X + 7.04 * V := by
    have he (i) : a * t i - 36 * μ i =
        (0.6 * a + 7.2) * b i + (36 - 8 * a) * (-v i) := by unfold t μ; ring
    have h := self_moment_eleven_triangle b (fun i => -v i)
      (show 0 ≤ 0.6 * a + 7.2 by linarith only [ha])
      (show 0 ≤ 36 - 8 * a by linarith only [ha'])
    simp only [neg_sq] at h
    simp only [he]
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hx)
      (mul_le_mul_of_nonneg_right ?_ hv))
    · linarith only [ha']
    · linarith only [ha]
  have h₂ : Real.sqrt (∑ i, (a * t i - 224 / 9 * μ i) ^ 2) ≤ 7.24 * X + 5.28 * V := by
    have he (i) : a * t i - 224 / 9 * μ i =
        (0.6 * a + 224 / 45) * b i + (8 * a - 224 / 9) * v i := by unfold t μ; ring
    simp only [he]
    refine (self_moment_eleven_triangle b v
      (show 0 ≤ 0.6 * a + 224 / 45 by linarith only [ha])
      (show 0 ≤ 8 * a - 224 / 9 by linarith only [ha])).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [ha']) hx)
      (mul_le_mul_of_nonneg_right (by linarith only [ha']) hv)
  linarith only [(Real.sqrt_le_iff.mp h₁).2, (Real.sqrt_le_iff.mp h₂).2,
    sq_nonneg X, sq_nonneg V, mul_nonneg hx hv]

end HarmonicMap
