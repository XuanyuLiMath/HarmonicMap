module

public import HarmonicMap.SixSphere.SelfCylCut
public import HarmonicMap.SixSphere.SelfCylSubtractSum

/-!
# Isolating an angular contribution to a spectral sum

III.2A.1 and III.4E.3 of `main.tex`. Remove finitely many
round components whose angular projection vanishes. A scalar
limit subtracts the total cost of the removed components.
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

/-- A cost bounded by every smooth extension of the same mode can be charged
to the round norms remaining after deleting the orthogonal components. -/
theorem self_cyl_isolate {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) (K : Submodule ℝ 𝓗) [K.HasOrthogonalProjection]
    {g : ℕ → 𝓛} {W : ℕ → ℝ → 𝓗}
    (hg : ∀ j, g j ∈ sphericalHarmonic 6 j) (hw : ∀ j, selfCylProfile e (g j) (W j))
    (ho : ∀ j, ⟪g j, (sphericalHarmonic 6 j).starProjection φ - g j⟫ = 0)
    (hz : ∀ j t, K.starProjection (W j t) = 0)
    (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) {L : ℝ}
    (hs : Summable (fun j => c j * ‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2))
    (hb : ∀ ψ Y, selfCylProfile e ψ Y →
      (∀ t, K.starProjection (Y t) = K.starProjection (U t)) →
      L ≤ ∑' j, c j * ‖(sphericalHarmonic 6 j).starProjection ψ‖ ^ 2) :
    Summable (fun j => c j * (‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2 - ‖g j‖ ^ 2)) ∧
      L ≤ ∑' j, c j * (‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2 - ‖g j‖ ^ 2) := by
  refine self_cyl_subtract_sum φ g hg
    (fun j => self_cyl_cut_orthogonal (hg j) (ho j)) c hc hs (fun N => ?_)
  obtain ⟨Y, hy, he⟩ := self_cyl_cut h K g W hw hz N
  exact hb _ Y hy he

end HarmonicMap
