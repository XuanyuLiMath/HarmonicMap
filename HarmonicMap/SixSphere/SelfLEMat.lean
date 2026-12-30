module

public import HarmonicMap.SixSphere.SelfLEProj
public import HarmonicMap.SixSphere.SelfAKPair

/-!
# Entrywise projection of a matrix coefficient

III.6B.1 of `main.tex`. Apply the scalar projection identity
to each matrix entry, then sum in the Frobenius norm.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- A continuous profile has continuous scalar entries. -/
theorem self_le_mat_entry {S : ℝ → 𝕄} (hs : ContinuousOn S (Icc (-1) 1)) (i j : Fin 6) :
    ContinuousOn (fun t => S t i j) (Icc (-1) 1) :=
  ((continuous_id (X := 𝕄)).matrix_elem i j).comp_continuousOn hs

/-- Continuity of the projected matrix on the whole line. -/
theorem self_le_mat_continuous (ν : Measure ℝ) (S : ℝ → 𝕄) :
    Continuous (selfLEMat ν S) :=
  continuous_matrix fun i j => self_le_proj_continuous ν (fun t => S t i j)

/-- The integrated Frobenius square in terms of its entries. -/
theorem self_le_frobenius (a : 𝔼) (ha : ‖a‖ = 1) {S : ℝ → 𝕄}
    (hs : ContinuousOn S (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, ‖S t‖ ^ 2 ∂ν) = ∑ i, ∑ j, ∫ t, S t i j ^ 2 ∂ν := by
  intro ν
  have hi (i j : Fin 6) : Integrable (fun t => S t i j ^ 2) ν :=
    self_pair_integrable a ha ((self_le_mat_entry hs i j).pow 2)
  simp_rw [self_ak_frobenius]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)

/-- The squared residual of each matrix coefficient gives the corresponding credit in (EV1). -/
theorem self_le_mat (a : 𝔼) (ha : ‖a‖ = 1) {S : ℝ → 𝕄}
    (hs : ContinuousOn S (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := selfLEMat ν S
    (∫ t, ‖S t - P t‖ ^ 2 ∂ν) = (∫ t, ‖S t‖ ^ 2 ∂ν) - ∫ t, ‖P t‖ ^ 2 ∂ν := by
  intro ν P
  have hp : ContinuousOn P (Icc (-1) 1) := (self_le_mat_continuous ν S).continuousOn
  rw [self_le_frobenius a ha (S := fun t => S t - P t) (hs.sub hp),
    self_le_frobenius a ha hs,
    self_le_frobenius a ha hp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (self_le_residual a ha (self_le_mat_entry hs i j)).2.2

end HarmonicMap
