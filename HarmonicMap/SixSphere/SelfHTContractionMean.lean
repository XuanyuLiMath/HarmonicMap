module

public import HarmonicMap.SixSphere.SelfModeParseval
public import HarmonicMap.SixSphere.SelfXYTwoSteps
import HarmonicMap.SixSphere.ExteriorTail
import HarmonicMap.Sphere.ParityParts

/-!
# Constant angular projection of the contraction

III.5B.1 of `main.tex`. Only the lowering component of degree one contributes
to the constant output of the scalar contraction.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The trace mass at degree one is the square of the mean contraction. -/
theorem self_ht_contraction_mean {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let b₁ := fun a => harmonicProj 5 1 (fun η : 𝕋 => b η a)
    let G := fun w : 𝔽 => (⟪w, b w⟫ : ℝ)
    ‖∑ a, degreeStep 5 0 a (b₁ a)‖ ^ 2 = (∫ η : 𝕋, G η ∂σ) ^ 2 := by
  intro b₁ G
  have hm (a : Fin (5 + 1)) : MemLp (fun η : 𝕋 => b η a) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hb)
  let φ := fun a => (hm a).toLp _
  have hφ (a : Fin (5 + 1)) : (fun η : 𝕋 => b η a) =ᵐ[σ] φ a := (hm a).coeFn_toLp.symm
  have hp : harmonicProj 5 0 (fun η : 𝕋 => G η) =
      contractStep 0 (ContinuousLinearMap.id ℝ 𝔽) φ :=
    harmonicProj_contract 0 (ContinuousLinearMap.id ℝ 𝔽) (g := fun η => b η) hφ
  have he : harmonicProj 5 0 (fun η : 𝕋 => G η) = ∑ a, degreeStep 5 0 a (b₁ a) := by
    rw [hp, contractStep]
    refine sum_congr rfl fun a _ => ?_
    rw [tensorStep, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    unfold b₁
    rw [harmonicProj_of_ae_eq (hφ a)]
    exact self_xy_two_zero (EuclideanSpace.single a 1) (φ a)
  have hG : MemLp (fun η : 𝕋 => G η) 2 σ :=
    memLp_of_continuous_sphere (continuous_subtype_val.inner hb)
  rw [← he, ← real_inner_self_eq_norm_sq,
    inner_eq_integral_of_aeeq _ _ (self_mode_mean hG) (self_mode_mean hG)]
  simp [sq]

end HarmonicMap
