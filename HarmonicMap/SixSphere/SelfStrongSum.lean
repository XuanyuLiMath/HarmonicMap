module

public import HarmonicMap.SixSphere.SelfStrongCollect
public import HarmonicMap.SixSphere.SelfStrongGreen
import Mathlib.Tactic.FunProp

/-!
# Integrating the two densities of the strong correction

III.2B.1, `main.tex` lines 10862–10883. The height and all remaining
components are continuous on the whole sphere, including the two poles.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integrate (AF) and (XY) while keeping the two contributions separate. -/
theorem self_strong_sum {z f y τ p D E : 𝕊 → ℝ} (cz : Continuous z) (cf : Continuous f)
    (cy : Continuous y) (ct : Continuous τ) (cp : Continuous p)
    (cD : Continuous D) (cE : Continuous E) (d α Λ h K : ℝ) :
    let b₀ : ℝ := 0.10
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let dk := fun ξ => 6 - 2 * b₀ + 24 * b₀ * z ξ ^ 2
    let w := fun ξ => h + (z ξ ^ 2 - 1 / 7) * K
    let G := fun ξ => -37.5 * d * p ξ + 31.25 * (k ξ * τ ξ + (α * z ξ - w ξ) * y ξ) * p ξ
    let R := fun ξ => 10 * k ξ * p ξ + (3.5 + 8 * b₀ - 88.5 * b₀ * z ξ ^ 2) * f ξ * τ ξ
    let W := fun ξ => f ξ * (37.5 * h + (18.5 / 7 - 38.5 * z ξ ^ 2) * K) * y ξ
    let L := fun ξ => 2.25 * (7 * f ξ * τ ξ - p ξ)
    let P := fun ξ => f ξ * z ξ * y ξ
    let B := fun ξ => 6.25 * (k ξ * τ ξ * p ξ + y ξ ^ 2 * (k ξ * f ξ))
    let Q := fun ξ => 2 * k ξ * p ξ + (-1.75 + 2 * b₀ - 23.75 * b₀ * z ξ ^ 2) * f ξ * τ ξ
    let N := fun ξ => y ξ ^ 2 * (f ξ * (3 * D ξ - dk ξ * τ ξ) + E ξ)
    let S := fun ξ => -75 * d * p ξ - 2 * (8.67 + 1.02 * z ξ ^ 2) * p ξ +
      (63.75 * k ξ * p ξ * τ ξ - (29.71 - 18.175 * z ξ ^ 2) * f ξ * τ ξ)
    let X := fun ξ => 62.5 * (α * z ξ - w ξ) * y ξ * p ξ +
      2 * f ξ * y ξ * (37.5 * h + (18.5 / 7 - 38.5 * z ξ ^ 2) * K - (3.5 + 7 * Λ) * α * z ξ) +
      2 * 0.10 * y ξ ^ 2 * (6.25 * k ξ * f ξ - f ξ * (3 * D ξ - dk ξ * τ ξ) - E ξ)
    Integrable S μ ∧ Integrable X μ ∧
      2 * ((∫ t : 𝕊, G t ∂μ) - ((∫ t : 𝕊, R t ∂μ) - (∫ t : 𝕊, W t ∂μ) +
        0.68 * (∫ t : 𝕊, L t ∂μ) + α * (3.5 * ∫ t : 𝕊, P t ∂μ)) +
        0.10 * ((∫ t : 𝕊, B t ∂μ) - ((∫ t : 𝕊, Q t ∂μ) + ∫ t : 𝕊, N t ∂μ)) -
        (α * Λ / 2.25) * (7 * 2.25 * ∫ t : 𝕊, P t ∂μ)) =
        (∫ t, S t ∂μ) + ∫ t, X t ∂μ := by
  intro b₀ k dk w G R W L P B Q N S X
  have ck : Continuous k := by unfold k; fun_prop
  have cdk : Continuous dk := by unfold dk; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have iG : Integrable G μ := integrable_sphere_of_continuous 6 _ (by unfold G; fun_prop)
  have iR : Integrable R μ := integrable_sphere_of_continuous 6 _ (by unfold R; fun_prop)
  have iW : Integrable W μ := integrable_sphere_of_continuous 6 _ (by unfold W; fun_prop)
  have iL : Integrable L μ := integrable_sphere_of_continuous 6 _ (by unfold L; fun_prop)
  have iP : Integrable P μ := integrable_sphere_of_continuous 6 _ (by unfold P; fun_prop)
  have iB : Integrable B μ := integrable_sphere_of_continuous 6 _ (by unfold B; fun_prop)
  have iQ : Integrable Q μ := integrable_sphere_of_continuous 6 _ (by unfold Q; fun_prop)
  have iN : Integrable N μ := integrable_sphere_of_continuous 6 _ (by unfold N; fun_prop)
  have iS : Integrable S μ := integrable_sphere_of_continuous 6 _ (by unfold S; fun_prop)
  have iX : Integrable X μ := integrable_sphere_of_continuous 6 _ (by unfold X; fun_prop)
  refine ⟨iS, iX, (self_strong_collect α Λ iG iR iW iL iP iB iQ iN).2.symm.trans ?_⟩
  rw [← integral_add iS iX]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
    self_strong_coefficients (z ξ) (f ξ) (y ξ) (τ ξ) (p ξ) (D ξ) (E ξ) d α Λ h K)

end HarmonicMap
