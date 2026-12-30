module

public import HarmonicMap.SixSphere.SelfG18Weighted
import HarmonicMap.SixSphere.SelfAxisFlip

/-!
# The length pairing ignores all off-diagonal entries

III.3A.1, `main.tex` lines 11807–11875. In the singular frame the
first-harmonic length is even separately in every source coordinate.
For a quadratic with zero diagonal each row pairs to zero by reflection.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

private theorem flip_row (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (T : 𝔼 →L[ℝ] 𝔼) (i : Fin 7) (hi : ⟪e i, T (e i)⟫ = 0) :
    (∫ ξ, ‖normalizedHarmonic u ξ‖ *
      (⟪(ξ : 𝔼), e i⟫ * ⟪e i, T ξ⟫) ∂μ) = 0 := by
  obtain ⟨R, _, he⟩ := self_axis_flip e i
  have hR (ξ : 𝔼) : R ξ = ξ - (2 * ⟪ξ, e i⟫) • e i := by
    refine InnerProductSpace.ext_inner_left_basis e.toBasis fun j => ?_
    rw [e.coe_toBasis, inner_sub_right, real_inner_smul_right,
      real_inner_comm (R ξ), he, real_inner_comm ξ (e j), e.inner_eq_ite]
    by_cases h : i = j
    · subst j
      simp
      ring
    · simp [h, Ne.symm h]
  have hL (ξ : 𝔼) : ‖normalizedHarmonic u (R ξ)‖ = ‖normalizedHarmonic u ξ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [normSq_normalizedHarmonic_eq hF hs, normSq_normalizedHarmonic_eq hF hs]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (R ξ), he, real_inner_comm ξ]
    split_ifs <;> simp
  let F := fun ξ : 𝔼 => ‖normalizedHarmonic u ξ‖ * (⟪ξ, e i⟫ * ⟪e i, T ξ⟫)
  have h (ξ : 𝔼) : F (R ξ) = -F ξ := by
    unfold F
    rw [hL, he, hR, map_sub, map_smul, inner_sub_right, real_inner_smul_right, hi]
    simp
  have hI := sphere_integral_comp_isometry R F
  simp_rw [h] at hI
  rw [integral_neg] at hI
  change (∫ ξ : 𝕊, F ξ ∂μ) = 0
  linarith only [hI]

/-- A quadratic with zero diagonal in the singular frame is orthogonal to
the normalized first-harmonic length. -/
theorem self_de_zero_diagonal (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : ∀ i, ⟪e i, T (e i)⟫ = 0) :
    (∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), T ξ⟫ ∂μ) = 0 := by
  have cid : Continuous fun ξ : 𝕊 => (ξ : 𝔼) := continuous_subtype_val
  have cL := ((normalizedHarmonic u).continuous.comp cid).norm
  have hi (i : Fin 7) : Integrable (fun ξ : 𝕊 => ‖normalizedHarmonic u ξ‖ *
      (⟪(ξ : 𝔼), e i⟫ * ⟪e i, T ξ⟫)) μ :=
    integrable_sphere_of_continuous 6 _ (cL.mul ((cid.inner continuous_const).mul
      (continuous_const.inner (T.continuous.comp cid))))
  have he (ξ : 𝕊) : ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), T ξ⟫ =
      ∑ i, ‖normalizedHarmonic u ξ‖ * (⟪(ξ : 𝔼), e i⟫ * ⟪e i, T ξ⟫) := by
    rw [← mul_sum, e.sum_inner_mul_inner]
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => hi i]
  exact sum_eq_zero fun i _ => flip_row hF hs T i (hT i)

end HarmonicMap
