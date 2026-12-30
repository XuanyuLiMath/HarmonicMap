module

public import HarmonicMap.Defs.SelfAK
import HarmonicMap.SixSphere.SelfAngularL2Joint
import HarmonicMap.SixSphere.SelfAngularL2Mass
import HarmonicMap.SixSphere.SelfAxesCoordinate
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuity of the first angular energy

III.5A of `main.tex`. Pair the linear field with its product by the
fixed angular multiplier. Both fields are continuous in angular L².
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Continuity up to the poles for the angular energy of the first mode. -/
theorem self_ak_linear_continuous (T : 𝕄) {A : ℝ → 𝕄}
    (cA : ContinuousOn A (Icc (-1) 1)) :
    ContinuousOn (fun z => ∫ η : 𝕋, selfAKTheta T η *
      ⟪selfAKLinear (A z) η, selfAKLinear (A z) η⟫ ∂σ) (Icc (-1) 1) := by
  let K := Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)
  let F := fun z (η : 𝕋) => selfAKLinear (A z) η
  let L : 𝕄 ≃ₗ[ℝ] (𝔽 →L[ℝ] 𝔽) := Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have ca : ContinuousOn (fun z : ℝ × 𝕋 => A z.1) K :=
    cA.comp continuous_fst.continuousOn fun _ hz => hz.1
  have cη : Continuous (fun z : ℝ × 𝕋 => (z.2 : 𝔽)) :=
    continuous_subtype_val.comp continuous_snd
  have cθ : Continuous (fun z : ℝ × 𝕋 => selfAKTheta T z.2) :=
    (self_axes_tests_continuous T).2.comp cη
  have cF : ContinuousOn F.uncurry K :=
    (continuousOn_const (c := Real.sqrt 6)).smul
      ((L.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn ca).clm_apply
        cη.continuousOn)
  have hG : IsAngularL2Family (fun z η => selfAKTheta T η • F z η) :=
    self_angular_l2_joint (cθ.continuousOn.smul cF)
  simpa only [real_inner_smul_left, F] using self_angular_l2_inner hG (self_angular_l2_joint cF)

end HarmonicMap
