module

public import HarmonicMap.SixSphere.SelfEvenAffine

/-!
# The residual of the even weak average

III.4B.1, `main.tex` lines 14111–14181. Removing the affine
projection in squared height leaves a continuous profile orthogonal
to the constant and the centered squared height.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1

/-- Continuity and the two vanishing moments of the residual in (WR5). -/
theorem self_wr_five_residual (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (sphereMeasure 𝔼).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    let μ := ∫ t, f t ∂ν
    let b := 14 * (∫ t, q t * f t ∂ν)
    let η := fun t => f t - (μ + 21 / 8 * q t * b)
    ContinuousOn η (Icc (-1) 1) ∧ (∫ t, η t ∂ν) = 0 ∧ (∫ t, q t * η t ∂ν) = 0 := by
  intro ν q μ b η
  refine ⟨?_, (self_even_affine a ha hf).2⟩
  have cq : ContinuousOn q (Icc (-1) 1) := (continuousOn_id.pow 2).sub continuousOn_const
  exact hf.sub (continuousOn_const.add ((continuousOn_const.mul cq).mul continuousOn_const))

end HarmonicMap
