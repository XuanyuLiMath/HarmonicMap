module

public import HarmonicMap.Sphere.Measure
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Linear angular moments in the adjacent-degree identity

III.2B.3, `main.tex` lines 11106–11124. The angular average of the
linear terms depends only on the mean displacement and the mean
of its radial projection.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Evaluate the linear angular terms against the two vector moments. -/
theorem self_adjacent_linear {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η)
    (j V E : 𝔽) (k : ℝ) :
    let F := ∫ η : 𝕋, b η ∂σ
    let G₁ := ∫ η : 𝕋, (⟪(η : 𝔽), b η⟫ : ℝ) • (η : 𝔽) ∂σ
    let W := fun w : 𝔽 => k * ⟪b w, j⟫ + (⟪b w, V⟫ + ⟪w, E⟫ * ⟪w, b w⟫)
    Integrable (fun η : 𝕋 => W η) σ ∧
      (∫ η : 𝕋, W η ∂σ) = k * ⟪F, j⟫ + (⟪F, V⟫ + ⟪G₁, E⟫) := by
  intro F G₁ W
  have ib := integrable_sphere_of_continuous 5 _ hb
  have ig : Integrable (fun η : 𝕋 => (⟪(η : 𝔽), b η⟫ : ℝ) • (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _
      ((continuous_subtype_val.inner (𝕜 := ℝ) hb).smul continuous_subtype_val)
  have i₁ : Integrable (fun η : 𝕋 => k * ⟪b η, j⟫) σ :=
    (ib.inner_const (𝕜 := ℝ) j).const_mul k
  have i₂ : Integrable (fun η : 𝕋 => ⟪b η, V⟫) σ := ib.inner_const V
  have i₃ : Integrable (fun η : 𝕋 => ⟪(η : 𝔽), E⟫ * ⟪(η : 𝔽), b η⟫) σ :=
    integrable_sphere_of_continuous 5 _
      ((continuous_subtype_val.inner continuous_const).mul (continuous_subtype_val.inner hb))
  have i₄ : Integrable (fun η : 𝕋 =>
      ⟪b η, V⟫ + ⟪(η : 𝔽), E⟫ * ⟪(η : 𝔽), b η⟫) σ := i₂.add i₃
  refine ⟨i₁.add i₄, ?_⟩
  have hF (a : 𝔽) : (∫ η : 𝕋, ⟪b η, a⟫ ∂σ) = ⟪F, a⟫ := by
    rw [real_inner_comm a F, show F = ∫ η : 𝕋, b η ∂σ from rfl, ← integral_inner ib]
    exact integral_congr_ae (Filter.Eventually.of_forall fun η => real_inner_comm a (b η))
  unfold W
  rw [integral_add i₁ i₄, integral_add i₂ i₃, integral_const_mul, hF j, hF V,
    real_inner_comm E G₁]
  unfold G₁
  rw [← integral_inner ig]
  refine congrArg (fun z : ℝ => k * ⟪F, j⟫ + (⟪F, V⟫ + z)) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [real_inner_smul_right, real_inner_comm E (η : 𝔽), mul_comm]

end HarmonicMap
