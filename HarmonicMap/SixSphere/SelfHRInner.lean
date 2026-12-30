module

public import HarmonicMap.SixSphere.SelfCylInner

/-!
# Pairing normalized radial factors

III.3B.3 and III.6A.1 of `main.tex`. A unit factor preserves angular inner
products. Thus the same matrix entry can be read on the link or on its
round projection.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- A common radial factor of unit norm preserves the entire pairing. -/
theorem self_hr_inner {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {f : ℝ → ℝ} {v w : 𝓗} {q ψ : 𝓛}
    (hq : selfCylProfile e q (fun z => f z • v))
    (hψ : selfCylProfile e ψ (fun z => f z • w)) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, f z ^ 2 ∂ν) = 1 → ⟪q, ψ⟫ = ⟪v, w⟫ := by
  intro a ν hn
  calc
    _ = ∫ z, f z ^ 2 * ⟪v, w⟫ ∂ν := by
      rw [self_cyl_profile_inner hq hψ]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
    _ = _ := by rw [integral_mul_const, hn, one_mul]

/-- Testing a first angular column automatically removes the other angular degrees. -/
theorem self_hr_inner_column {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {j : ℕ} {φ q ψ : 𝓛} {U W : ℝ → 𝓗}
    (hu : selfCylProfile e ((sphericalHarmonic 6 j).starProjection φ) U)
    (hq : selfCylProfile e q (fun z => (sphericalHarmonic 5 1).starProjection (U z)))
    (hψ : ψ ∈ sphericalHarmonic 6 j) (hw : selfCylProfile e ψ W)
    (hv : ∀ z, W z ∈ sphericalHarmonic 5 1) :
    ⟪φ, ψ⟫ = ⟪q, ψ⟫ := by
  have he : ⟪(sphericalHarmonic 6 j).starProjection φ, ψ⟫ = ⟪φ, ψ⟫ := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hψ]
  rw [← he, self_cyl_profile_inner hu hw, self_cyl_profile_inner hq hw]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (hv z)]

end HarmonicMap
