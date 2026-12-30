module

public import HarmonicMap.SixSphere.SelfAdjacentRadial
public import HarmonicMap.SixSphere.SelfPairIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The shift of the derivative of the lowering quadratic

III.5C.3 of `main.tex`. Test the scalar projection onto b with the
affine radial multiplier of III.2B.3. The signed height measure
already includes the endpoint density.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Move the divergence term of the current onto the derivative of Y. -/
theorem self_sc_ibp (a : 𝔼) (ha : ‖a‖ = 1) (b : 𝔽) {Y D : ℝ → 𝔽}
    (hY : ContinuousOn Y (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt Y ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (-1 + 9.4 * t ^ 2 - 7.2 * (t ^ 2) ^ 2) * ⟪Y t, b⟫ ∂ν) =
      ∫ t, t * (1 - 0.8 * t ^ 2) * ⟪D t, b⟫ ∂ν := by
  intro ν
  let f := fun t => (⟪Y t, b⟫ : ℝ)
  let g := fun t => (⟪D t, b⟫ : ℝ)
  have hf : ContinuousOn f (Icc (-1) 1) := hY.inner continuousOn_const
  have hg : ContinuousOn g (Icc (-1) 1) := hD.inner continuousOn_const
  have he (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt f (g t / (1 - t ^ 2)) t := by
    simpa only [g, inner_zero_right, zero_add, real_inner_smul_left, div_eq_inv_mul]
      using (hd t ht).inner ℝ (hasDerivAt_const t b)
  let A := fun t : ℝ => -1 + 9.4 * t ^ 2 - 7.2 * (t ^ 2) ^ 2
  let w := fun t : ℝ => t * (1 - 0.8 * t ^ 2)
  have ca : Continuous A := by unfold A; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have ia : Integrable (fun t => A t * f t) ν :=
    self_pair_integrable a ha (ca.continuousOn.mul hf)
  have iw : Integrable (fun t => w t * g t) ν :=
    self_pair_integrable a ha (cw.continuousOn.mul hg)
  apply Eq.symm
  apply sub_eq_zero.mp
  change (∫ t, w t * g t ∂ν) - (∫ t, A t * f t ∂ν) = 0
  rw [← integral_sub iw ia]
  refine Eq.trans ?_ (self_adjacent_radial a ha hf hg he 1 (-0.8)).2
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [A, w]
  ring

end HarmonicMap
