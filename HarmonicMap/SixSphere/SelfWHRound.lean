module

public import HarmonicMap.SixSphere.SelfWHZonal
public import HarmonicMap.SixSphere.SelfWHCenter
import HarmonicMap.Sphere.QuadraticMoment

/-!
# Scalar height projections in round coordinates

III.4A.4, `main.tex` lines 13863–13886. Identify the zonal
coefficients by integrals and keep the exact residual norms.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The recurrence, the two Bessel inequalities and the off-axis estimate
in one component of the target. -/
theorem self_wh_round {a : 𝔼} (ha : ‖a‖ = 1) (f : 𝔼 → ℝ)
    (hf : MemLp (fun ξ : 𝕊 => f ξ) 2 μ) :
    let g := fun ξ : 𝔼 => ⟪ξ, a⟫ * f ξ
    let U := fun j => harmonicComponentSq 6 j f
    let V := fun j => harmonicComponentSq 6 j g
    let F := fun j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * f ξ ∂μ
    let Z := fun j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * g ξ ∂μ
    (∀ j, F j ^ 2 ≤ U j) ∧ (∀ j, Z j ^ 2 ≤ V j) ∧
    (∀ j, Z j = selfZonalC j * F (j + 1) + selfZonalLower j * F (j - 1)) ∧
    20 * (V 1 - Z 1 ^ 2) - 25 * (V 3 - Z 3 ^ 2) ≤
      1.5 * (U 2 - F 2 ^ 2 + (U 4 - F 4 ^ 2)) := by
  intro g U V F Z
  obtain ⟨P, he, hn, h₀, hs, hp, hu, hd⟩ := self_wh_zonal a ha
  let x := hf.toLp _
  let y := sphereMul 6 a x
  have hx : ⇑x =ᵐ[μ] fun ξ => f ξ := hf.coeFn_toLp
  have hy : ⇑y =ᵐ[μ] fun ξ => g ξ := sphereMul_toLp (d := 6) a hf
  have hF (j : ℕ) : ⟪P j, x⟫ = F j := inner_eq_integral_of_aeeq _ _ (he j) hx
  have hZ (j : ℕ) : ⟪P j, y⟫ = Z j := inner_eq_integral_of_aeeq _ _ (he j) hy
  have hU (j : ℕ) : ‖(sphericalHarmonic 6 j).starProjection x‖ ^ 2 = U j := by
    unfold U
    rw [harmonicComponentSq_eq_normSq, harmonicProj_of_ae_eq hx.symm]
  have hV (j : ℕ) : ‖(sphericalHarmonic 6 j).starProjection y‖ ^ 2 = V j := by
    unfold V
    rw [harmonicComponentSq_eq_normSq, harmonicProj_of_ae_eq hy.symm]
  obtain ⟨hr, ht⟩ := self_wh_center ha P hn h₀ hp hu hd x
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · rw [← hU, ← hF]
    exact sub_nonneg.mp (hr j x)
  · rw [← hV, ← hZ]
    exact sub_nonneg.mp (hr j y)
  · rw [← hZ, ← hF, ← hF]
    unfold y
    rw [← sphereMul_symm, hs, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  · simp only [← hV, ← hZ, ← hU, ← hF]
    exact ht

end HarmonicMap
