module

public import HarmonicMap.SixSphere.SelfLUMean

/-!
# Matrix coefficients of the varying source

III.6B.3 of `main.tex`. Express the mass of the constant projection
and the weighted mass of the full profile through the scalar entries.
-/

open MeasureTheory Set Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The squared mass of the constant projection is the sum of squared entry means. -/
theorem self_lz_matrix (a : 𝔼) (ha : ‖a‖ = 1) {S : ℝ → 𝕄}
    (hs : ContinuousOn S (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ‖∫ t, S t ∂ν‖ ^ 2 = ∑ i, ∑ j, (∫ t, S t i j ∂ν) ^ 2 := by
  intro ν
  rw [self_ak_frobenius]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (fun x : ℝ => x ^ 2) (self_lu_entry a ha hs i j)

/-- A common radial weight distributes over all entries of the Frobenius square. -/
theorem self_lz_frobenius (a : 𝔼) (ha : ‖a‖ = 1) {S : ℝ → 𝕄}
    (hs : ContinuousOn S (Icc (-1) 1)) (P : ℝ → ℝ) (hp : Continuous P) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, P t * ‖S t‖ ^ 2 ∂ν) = ∑ i, ∑ j, ∫ t, P t * (S t i j) ^ 2 ∂ν := by
  intro ν
  have hi (i j : Fin 6) : Integrable (fun t => P t * S t i j ^ 2) ν :=
    self_pair_integrable a ha (hp.continuousOn.mul ((self_le_mat_entry hs i j).pow 2))
  simp only [self_ak_frobenius, mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)

end HarmonicMap
