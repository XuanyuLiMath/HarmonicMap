module

public import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum

/-!
# Linear tests for the weak degree-one sources

III.4F.2, (WH6) of `main.tex`, lines 15657–15686. The unscaled
linear form on the angular sphere has norm equal to the length
of its representing vector divided by √6.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓗" => Lp ℝ 2 σ

/-- The linear form is already a first harmonic, with the angular normalization in (WH6). -/
theorem self_wh_six_lift (b : 𝔽) :
    let w := harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), b⟫ : ℝ))
    w ∈ sphericalHarmonic 5 1 ∧ (⇑w =ᵐ[σ] fun η => ⟪(η : 𝔽), b⟫) ∧
      ‖w‖ = ‖b‖ / Real.sqrt 6 := by
  intro w
  obtain ⟨v, hv, he, hn⟩ := exists_linear_mem (d := 5) b
  have hw : w = v :=
    (harmonicProj_of_ae_eq he.symm).trans (Submodule.starProjection_eq_self_iff.mpr hv)
  rw [hw]
  refine ⟨hv, he, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg v), hn, show ((5 : ℕ) : ℝ) + 1 = 6 by norm_num,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg b)]

/-- Pairing any angular field with the lifted vector gives its linear moment. -/
theorem self_wh_six_lift_inner (b : 𝔽) (φ : 𝓗) :
    let w := harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), b⟫ : ℝ))
    ⟪φ, w⟫ = ∫ η : 𝕋, φ η * ⟪(η : 𝔽), b⟫ ∂σ := by
  intro w
  exact inner_eq_integral_of_aeeq φ w Filter.EventuallyEq.rfl (self_wh_six_lift b).2.1

end HarmonicMap
