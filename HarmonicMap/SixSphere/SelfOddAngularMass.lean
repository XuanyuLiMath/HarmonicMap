module

public import HarmonicMap.Defs.SixSphereHarmonics
import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Sphere.Measure

/-!
# Integrability of angular projection masses

III.3B.3, `main.tex` lines 12261–12370. A continuous ambient profile
gives a continuous family of angular functions, including at the poles.
The squared projection norm is thus integrable under the height law.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Every angular projection varies continuously and has integrable squared norm. -/
theorem self_odd_angular_mass (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (f : 𝔼 → ℝ)
    (hf : Continuous f) (k : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := fun z : ℝ => harmonicProj 5 k (fun η : 𝕋 =>
      f (B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a))
    Continuous Y ∧ Integrable (fun z => ‖Y z‖ ^ 2) ν := by
  intro ν Y
  let G : C(ℝ × 𝕋, ℝ) := ⟨_, hf.comp (self_angular_map_continuous B a)⟩
  let P := (sphericalHarmonic 5 k).starProjection.comp (ContinuousMap.toLp (E := ℝ) 2 σ ℝ)
  have hP (g : C(𝕋, ℝ)) : harmonicProj 5 k g = P g :=
    harmonicProj_of_ae_eq (ContinuousMap.coeFn_toLp (p := 2) («μ» := σ) (𝕜 := ℝ) g).symm
  have hY : Continuous Y := by
    have he : Y = P ∘ G.curry := funext fun z => hP (G.curry z)
    rw [he]
    exact P.continuous.comp G.curry.continuous
  have hz : Continuous (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have hm := hY.norm.pow 2
  exact ⟨hY, (integrable_map_measure hm.aestronglyMeasurable hz.aemeasurable).mpr
    (integrable_sphere_of_continuous 6 _ (hm.comp hz))⟩

end HarmonicMap
