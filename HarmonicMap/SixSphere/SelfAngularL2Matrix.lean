module

public import HarmonicMap.Defs.SelfAngularL2
public import HarmonicMap.SixSphere.SelfAngularL2Joint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-!
# Angular fields depending on a matrix profile

III.5A.1 of `main.tex`. The multiplier is fixed along height. Both the lowering cubic
and the projected multiplier product vary continuously in angular L².
-/

open MeasureTheory Metric Matrix Finset Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓛" => Lp ℝ 2 σ

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem angular_l2_matrix {A : ℝ → 𝕄} (hA : ContinuousOn A (Icc (-1) 1)) :
    ContinuousOn (fun z : ℝ × 𝕋 => Matrix.toEuclideanLin (A z.1) (z.2 : 𝔽)) 𝕂 := by
  have c : ContinuousOn (fun z : ℝ × 𝕋 => A z.1) 𝕂 :=
    hA.comp continuous_fst.continuousOn fun _ hz => hz.1
  have d : Continuous (fun z : ℝ × 𝕋 => (z.2 : 𝔽)) :=
    continuous_subtype_val.comp continuous_snd
  let L : 𝕄 →ₗ[ℝ] (𝔽 →L[ℝ] 𝔽) :=
    { toFun := fun X => (Matrix.toEuclideanLin X).toContinuousLinearMap
      map_add' := by
        intro X Y
        apply ContinuousLinearMap.ext
        intro w
        change Matrix.toEuclideanLin (X + Y) w =
          Matrix.toEuclideanLin X w + Matrix.toEuclideanLin Y w
        rw [map_add, LinearMap.add_apply]
      map_smul' := by
        intro a X
        apply ContinuousLinearMap.ext
        intro w
        change Matrix.toEuclideanLin (a • X) w = a • Matrix.toEuclideanLin X w
        rw [map_smul, LinearMap.smul_apply] }
  exact (L.continuous_of_finiteDimensional.comp_continuousOn c).clm_apply d.continuousOn

/-- The normalized lowering field varies continuously with its matrix. -/
theorem self_angular_l2_lower {A : ℝ → 𝕄} (hA : ContinuousOn A (Icc (-1) 1)) :
    IsAngularL2Family (fun t η => selfAKLower (A t) η) := by
  apply self_angular_l2_joint
  have c := angular_l2_matrix hA
  have d : ContinuousOn (fun z : ℝ × 𝕋 => (z.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  exact (continuousOn_const (c := (Real.sqrt 3)⁻¹)).smul
    ((((continuousOn_const (c := 2 * Real.sqrt 24)).mul
      (d.inner (𝕜 := ℝ) c)).smul d).sub
      (((continuousOn_const (c := Real.sqrt 6)).mul (d.norm.pow 2)).smul c))

/-- The angular cubic of the multiplier product, with its componentwise projection. -/
theorem self_angular_l2_product (T : 𝕄) {A : ℝ → 𝕄} (hA : ContinuousOn A (Icc (-1) 1)) :
    let F := fun t (w : 𝔽) => selfAKTheta T w • selfAKLinear (A t) w
    ContinuousOn (fun t i => harmonicProj 5 3 (fun η : 𝕋 => F t η i)) (Icc (-1) 1) ∧
    IsAngularL2Family (fun t η => selfAKProduct T (A t) η) := by
  intro F
  have c := angular_l2_matrix hA
  have d : Continuous (fun z : ℝ × 𝕋 => selfAKTheta T z.2) :=
    (self_axes_tests_continuous T).2.comp (continuous_subtype_val.comp continuous_snd)
  have h : IsAngularL2Family (fun t η => F t η) :=
    self_angular_l2_joint (d.continuousOn.smul ((continuousOn_const (c := Real.sqrt 6)).smul c))
  exact self_angular_l2_projection (F := F) h 3

end HarmonicMap
