module

public import HarmonicMap.SixSphere.SelfCylIsolate
public import HarmonicMap.SixSphere.SelfCylMass

/-!
# The mass bound after orthogonal subtraction

III.2A.1 and III.4E.3 of `main.tex`. Apply the finite
subtraction argument with constant spectral weights.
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

/-- Parseval on the round sphere for an arbitrary square integrable field. -/
theorem self_cyl_parseval (φ : 𝓛) :
    HasSum (fun j => ‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2) (‖φ‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using hasSum_inner_starProjection (d := 6) φ φ

/-- Angular mass is bounded by the remaining round mass after orthogonal subtraction. -/
theorem self_cyl_bessel {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) (K : Submodule ℝ 𝓗) [K.HasOrthogonalProjection]
    {g : ℕ → 𝓛} {W : ℕ → ℝ → 𝓗}
    (hg : ∀ j, g j ∈ sphericalHarmonic 6 j) (hw : ∀ j, selfCylProfile e (g j) (W j))
    (ho : ∀ j, ⟪g j, (sphericalHarmonic 6 j).starProjection φ - g j⟫ = 0)
    (hz : ∀ j t, K.starProjection (W j t) = 0) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun j => ‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2 - ‖g j‖ ^ 2
    Summable A ∧ (∫ t, ‖K.starProjection (U t)‖ ^ 2 ∂ν) ≤ ∑' j, A j := by
  intro a ν A
  have hs : Summable (fun j => 1 * ‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2) :=
    (self_cyl_parseval φ).summable.mul_left 1
  let L := ∫ t, ‖K.starProjection (U t)‖ ^ 2 ∂ν
  have hb (ψ : 𝓛) (Y : ℝ → 𝓗) (hy : selfCylProfile e ψ Y)
      (he : ∀ t, K.starProjection (Y t) = K.starProjection (U t)) :
      L ≤ ∑' j, 1 * ‖(sphericalHarmonic 6 j).starProjection ψ‖ ^ 2 := by
    simp only [one_mul, (self_cyl_parseval ψ).tsum_eq]
    exact self_cyl_contract (V := fun t => K.starProjection (U t)) hy K fun t _ => (he t).symm
  simpa only [one_mul] using self_cyl_isolate h K hg hw ho hz (fun _ => 1)
    (fun _ => zero_le_one) hs hb

end HarmonicMap
