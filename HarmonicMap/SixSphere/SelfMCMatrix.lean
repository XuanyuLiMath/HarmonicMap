module

public import HarmonicMap.Defs.SelfMC
public import HarmonicMap.SixSphere.SelfLZMatrix
public import HarmonicMap.SixSphere.SelfLEMat

/-!
# Two entrywise matrix tests

III.6B.3 of `main.tex`. The full and projected costs
both sum over all entries of the matrix. No symmetry
is needed to exchange the finite sums.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Matrix version of the two constant-mode charges. -/
theorem self_mc_matrix_mean (a : 𝔼) (ha : ‖a‖ = 1) {X : ℝ → ℝ → ℝ → 𝕄}
    (hx : ContinuousOn (X 1 0) (Icc (-1) 1)) (hy : ContinuousOn (X 0 1) (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMCMatrix (selfLZMean ν) X =
      ‖∫ t, X 1 0 t ∂ν‖ ^ 2 / 20 + ‖∫ t, X 0 1 t ∂ν‖ ^ 2 / 280 := by
  intro ν
  rw [self_lz_matrix a ha hx, self_lz_matrix a ha hy]
  simp only [ν, selfMCMatrix, selfLZMean, Finset.sum_add_distrib, Finset.sum_div]

/-- Matrix version of the two integrated charges. -/
theorem self_mc_matrix_mass (a : 𝔼) (ha : ‖a‖ = 1) {X : ℝ → ℝ → ℝ → 𝕄}
    (hx : ContinuousOn (X 1 0) (Icc (-1) 1)) (hy : ContinuousOn (X 0 1) (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMCMatrix (selfLZMass ν) X =
      (∫ t, ‖X 1 0 t‖ ^ 2 ∂ν) / 20 + (∫ t, ‖X 0 1 t‖ ^ 2 ∂ν) / 280 := by
  intro ν
  rw [self_le_frobenius a ha hx, self_le_frobenius a ha hy]
  simp only [ν, selfMCMatrix, selfLZMass, Finset.sum_add_distrib, Finset.sum_div]

end HarmonicMap
