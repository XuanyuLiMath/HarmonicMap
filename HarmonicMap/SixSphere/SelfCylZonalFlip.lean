module

public import HarmonicMap.SixSphere.SelfWHZonal
import HarmonicMap.SixSphere.SelfFlipDegree
import HarmonicMap.SixSphere.SelfZonalBasic
import HarmonicMap.Analysis.L2Parseval
import Mathlib.Tactic.Ring

/-!
# The quadratic zonal coefficient under axial reflection

III.3C.5 and III.4E.3 of `main.tex`. Each raising step along the last
axis reverses the reflection sign. Two steps from the constant mode
therefore give a fixed vector of the reflection.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- Averaging a field with its axial reflection preserves the degree-two zonal coefficient. -/
theorem self_cyl_zonal_flip (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (φ : 𝓛) :
    let a := e (Fin.last 6)
    let p := (2 : ℝ)⁻¹ • (φ + T φ)
    (∫ ξ, selfZonal 2 ⟪(ξ : 𝔼), a⟫ * p ξ ∂μ) =
      ∫ ξ, selfZonal 2 ⟪(ξ : 𝔼), a⟫ * φ ξ ∂μ := by
  intro a p
  obtain ⟨P, he, -, -, -, hp, hu, -⟩ := self_wh_zonal a (e.norm_eq_one _)
  have hd (j : ℕ) (w : 𝓛) : T (dirStep 6 j a w) = -dirStep 6 j a (T w) := by
    have h := (self_flip_degree e hT h₀ hm j).2.2 (Fin.last 6) w
    rw [ite_eq_left rfl, neg_one_smul] at h
    exact h
  have h₁ : T (P 1) = -P 1 := by
    have h := congrArg T (hu 0)
    rw [hd, h₀ _ (hp 0), hu 0, map_smul, ← smul_neg] at h
    exact smul_right_injective _ (self_zonal_c_pos 0).ne' h.symm
  have h₂ : T (P 2) = P 2 := by
    have h := congrArg T (hu 1)
    rw [hd, h₁, map_neg, neg_neg, hu 1, map_smul] at h
    exact smul_right_injective _ (self_zonal_c_pos 1).ne' h.symm
  have hi := T.inner_map_map (P 2) φ
  rw [h₂] at hi
  rw [← inner_eq_integral_of_aeeq (P 2) p (he 2) Filter.EventuallyEq.rfl,
    ← inner_eq_integral_of_aeeq (P 2) φ (he 2) Filter.EventuallyEq.rfl]
  unfold p
  rw [real_inner_smul_right, inner_add_right, hi]
  ring

end HarmonicMap
