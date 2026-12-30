module

public import HarmonicMap.SixSphere.SelfLEMat

/-!
# Summing the scalar column bound in Frobenius norm

III.6B.1 of `main.tex`, (EV2). Each radial weight is common to all
matrix entries, so summing the scalar estimate preserves its coefficients.
-/

open MeasureTheory Metric Set Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lg_weighted_frobenius (a : 𝔼) (ha : ‖a‖ = 1) {W : ℝ → 𝕄}
    (hw : ContinuousOn W (Icc (-1) 1)) {q : ℝ → ℝ} (hq : Continuous q) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, q t * ‖W t‖ ^ 2 ∂ν) = ∑ i, ∑ j, ∫ t, q t * W t i j ^ 2 ∂ν := by
  intro ν
  have hi (i j : Fin 6) : Integrable (fun t => q t * W t i j ^ 2) ν :=
    self_pair_integrable a ha (hq.continuousOn.mul ((self_le_mat_entry hw i j).pow 2))
  simp only [self_ak_frobenius, mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)

/-- The matrix form of (EV2) follows by summing its scalar instances. -/
theorem self_lg_matrix (a : 𝔼) (ha : ‖a‖ = 1) (α : ℝ) {W D H K : ℝ → 𝕄} {P : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (hh : ContinuousOn H (Icc (-1) 1)) (hk : ContinuousOn K (Icc (-1) 1))
    (hp : Continuous P) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let B := fun t => 6.3536 + 1.14 * s t
    (∀ i j, (∫ t, H t i j ^ 2 ∂ν) / 20 + (∫ t, K t i j ^ 2 ∂ν) / 280 ≤
      8.30 * α * ((∫ t, B t * D t i j ^ 2 ∂ν) - 50.2 * (∫ t, W t i j ^ 2 ∂ν) -
        13.5 * (∫ t, s t * W t i j ^ 2 ∂ν)) + ∫ t, P (t ^ 2) * W t i j ^ 2 ∂ν) →
    (∫ t, ‖H t‖ ^ 2 ∂ν) / 20 + (∫ t, ‖K t‖ ^ 2 ∂ν) / 280 ≤
      8.30 * α * ((∫ t, B t * ‖D t‖ ^ 2 ∂ν) - 50.2 * (∫ t, ‖W t‖ ^ 2 ∂ν) -
        13.5 * (∫ t, s t * ‖W t‖ ^ 2 ∂ν)) + ∫ t, P (t ^ 2) * ‖W t‖ ^ 2 ∂ν := by
  intro ν s B h
  have cs : Continuous s := continuous_const.sub (continuous_id.pow 2)
  have cb : Continuous B := continuous_const.add (continuous_const.mul cs)
  have cp : Continuous (fun t : ℝ => P (t ^ 2)) := hp.comp (continuous_id.pow 2)
  rw [self_le_frobenius a ha hh, self_le_frobenius a ha hk, lg_weighted_frobenius a ha hd cb,
    self_le_frobenius a ha hw, lg_weighted_frobenius a ha hw cs,
    lg_weighted_frobenius a ha hw cp]
  simp only [sum_div, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

end HarmonicMap
