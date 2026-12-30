module

public import HarmonicMap.SixSphere.SelfXYOneIntegrable
import HarmonicMap.SixSphere.SelfXYOneVariance
import HarmonicMap.SixSphere.SelfXYOneCovariance
import HarmonicMap.Analysis.IntegralCauchySchwarz

/-!
# Transferring the angular decomposition to the sphere

III.4C.1, `main.tex` lines 14676–14685. Split the squared mass
into the height integral of the squared mean and that of the
angular variance. Apply Cauchy–Schwarz separately to the means
and to the angular covariance.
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

private theorem xy_one_transfer_sq (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (f : 𝔼 → ℝ) (hf : Continuous fun ξ : 𝕊 => f ξ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun (u : 𝔼 → ℝ) z => ∫ η, u (F z η) ∂σ
    let m := M f
    let r := fun z => M (fun x => f x ^ 2) z - m z ^ 2
    Integrable (fun z => m z ^ 2) ν ∧ Integrable r ν ∧ (∀ᵐ z ∂ν, 0 ≤ r z) ∧
      (∫ ξ : 𝕊, f ξ ^ 2 ∂μ) = (∫ z, m z ^ 2 ∂ν) + (∫ z, r z ∂ν) := by
  intro ν F M m r
  obtain ⟨i₁, i₂, he, hc⟩ := self_xy_one_integrable B a h ha p hp f f hf hf
  have im : Integrable (fun z => m z ^ 2) ν := by
    simp only [sq]
    exact i₁
  have iF : Integrable (M (fun x => f x ^ 2)) ν := by
    simp only [sq]
    exact i₂
  refine ⟨im, iF.sub im, ?_, ?_⟩
  · filter_upwards [hc] with z hz
    refine sub_nonneg.mpr ?_
    change m z ^ 2 ≤ ∫ η, f (F z η) ^ 2 ∂σ
    rw [self_xy_one_variance hz.1]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  · unfold r
    rw [integral_sub iF im, add_sub_cancel]
    simp only [sq]
    exact he

/-- The constant and centered angular pairings in (XY1) have separate squared bounds. -/
theorem self_xy_one_transfer (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (f g : 𝔼 → ℝ) (hf : Continuous fun ξ : 𝕊 => f ξ) (hg : Continuous fun ξ : 𝕊 => g ξ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun (u : 𝔼 → ℝ) z => ∫ η, u (F z η) ∂σ
    let m := M f
    let n := M g
    let r := fun z => M (fun x => f x ^ 2) z - m z ^ 2
    let s := fun z => M (fun x => g x ^ 2) z - n z ^ 2
    (0 ≤ ∫ z, r z ∂ν) ∧ (0 ≤ ∫ z, s z ∂ν) ∧
      (∫ ξ : 𝕊, f ξ ^ 2 ∂μ) = (∫ z, m z ^ 2 ∂ν) + (∫ z, r z ∂ν) ∧
      (∫ ξ : 𝕊, g ξ ^ 2 ∂μ) = (∫ z, n z ^ 2 ∂ν) + (∫ z, s z ∂ν) ∧
      (∫ z, m z * n z ∂ν) ^ 2 ≤ (∫ z, m z ^ 2 ∂ν) * (∫ z, n z ^ 2 ∂ν) ∧
      ((∫ ξ : 𝕊, f ξ * g ξ ∂μ) - (∫ z, m z * n z ∂ν)) ^ 2 ≤
        (∫ z, r z ∂ν) * (∫ z, s z ∂ν) := by
  intro ν F M m n r s
  obtain ⟨im, ir, hr, hf'⟩ := xy_one_transfer_sq B a h ha p hp f hf
  obtain ⟨in', is', hs, hg'⟩ := xy_one_transfer_sq B a h ha p hp g hg
  obtain ⟨imn, ifg, he, hc⟩ := self_xy_one_integrable B a h ha p hp f g hf hg
  refine ⟨integral_nonneg_of_ae hr, integral_nonneg_of_ae hs, hf', hg', ?_, ?_⟩
  · exact sq_integral_le_of_sq_le imn im in' (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      fun z => (mul_pow (m z) (n z) 2).le
  · rw [he, ← integral_sub ifg imn]
    refine self_xy_one_covariance_radial ir is' (ifg.sub imn) hr hs ?_
    filter_upwards [hc] with z hz
    exact self_xy_one_covariance hz.1 hz.2

end HarmonicMap
