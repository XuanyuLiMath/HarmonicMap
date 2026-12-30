module

public import HarmonicMap.SixSphere.SelfZonalOrtho
public import HarmonicMap.SixSphere.SelfZonalApprox
import HarmonicMap.SixSphere.SelfZonalClosed
import HarmonicMap.Analysis.L2Parseval

/-!
# Parseval for continuous zonal profiles

III.2D.3, `main.tex` lines 11662–11776. The signed height law is
supported on the closed height interval. Approximation on that
interval suffices for the squared coefficient sum.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Parseval in the height law for a continuous scalar profile. -/
theorem self_zonal_parseval (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    HasSum (fun j => selfZonalCoeff ν f j ^ 2) (∫ t, f t ^ 2 ∂ν) := by
  intro ν
  have hm (j : ℕ) : MemLp (selfZonal j) 2 ν :=
    self_gap_mem a ha (self_zonal_continuous j).continuousOn
  let P := fun j => (hm j).toLp _
  let g := (self_gap_mem a ha hf).toLp _
  have hp (j : ℕ) : ⇑(P j) =ᵐ[ν] selfZonal j := (hm j).coeFn_toLp
  have hg : ⇑g =ᵐ[ν] f := (self_gap_mem a ha hf).coeFn_toLp
  have ho : Orthonormal ℝ P := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_eq_integral_of_aeeq (P i) (P j) (hp i) (hp j)]
    exact (self_zonal_symm ν j i).trans (self_zonal_ortho a ha i j)
  have hsum := self_zonal_closed ho (self_zonal_approx a ha hf P g hp hg)
  have h (i : ℕ) : ⟪P i, g⟫ = selfZonalCoeff ν f i :=
    inner_eq_integral_of_aeeq (P i) g (hp i) hg
  simpa only [h, inner_eq_integral_of_aeeq g g hg hg, ← sq] using hsum

/-- A profile and its product with height have squared masses differing
by the squared-radius-weighted mass of the profile. -/
theorem self_zonal_difference (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, f t ^ 2 ∂ν) - (∫ t, (t * f t) ^ 2 ∂ν) = ∫ t, (1 - t ^ 2) * f t ^ 2 ∂ν := by
  intro ν
  have hi : Integrable (fun t => f t ^ 2) ν := self_pair_integrable a ha (hf.pow 2)
  have hj : Integrable (fun t => (t * f t) ^ 2) ν :=
    self_pair_integrable a ha ((continuousOn_id.mul hf).pow 2)
  rw [← integral_sub hi hj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [mul_pow, sub_mul, one_mul]

end HarmonicMap
