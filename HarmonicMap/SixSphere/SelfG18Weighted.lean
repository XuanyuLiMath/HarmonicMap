module

public import HarmonicMap.SixSphere.WeightedMean
public import HarmonicMap.SixSphere.TestLinear

/-!
# The length pairing on an arbitrary quadratic component

III.1.26, `main.tex` lines 10158–10175. Apply the quadratic part of
(EM2) to any degree-two class. This permits restriction to the even
part in the last axis before applying Cauchy–Schwarz.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem quadratic_representation {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    ∃ (y : 𝔼 → ℝ) (β : ℝ) (T : 𝔼 →L[ℝ] 𝔼) (h : 𝔼 → ℝ), QuadraticSplit y β T h ∧
      ⇑φ =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), T ξ⟫ := by
  obtain ⟨P, -, -, hae⟩ := exists_harmonicPoly_of_mem hφ
  let y := fun ξ : 𝔼 => MvPolynomial.eval (fun i => ξ i) P
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := contDiffOn_homExt_evalPoly 6 P
  have hl (v : 𝔼) : (∫ ξ, ⟪(ξ : 𝔼), v⟫ * y ξ ∂μ) = 0 := by
    obtain ⟨p, hp, ha, -⟩ := exists_linear_mem (d := 6) v
    rw [← inner_eq_integral_of_aeeq p φ ha hae]
    exact (sphericalHarmonic_orthogonalFamily 6) (by decide : 1 ≠ 2) ⟨p, hp⟩ ⟨φ, hφ⟩
  obtain ⟨T, h, hT⟩ := exists_quadraticSplit hy hl rfl
  refine ⟨y, _, T, h, hT, ?_⟩
  have he := hT.harmonicProj_two hy
  rw [harmonicProj_of_ae_eq (show (fun ξ : 𝕊 => y ξ) =ᵐ[μ] ⇑φ from hae.symm),
    Submodule.starProjection_eq_self_iff.mpr hφ] at he
  exact he

/-- The angular term in (EM2) can be bounded using just the slices of
the quadratic that actually pairs with the length. -/
theorem self_g_eighteen_weighted {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    64 * (∫ ξ, ‖normalizedHarmonic u ξ‖ * φ ξ ∂μ) ^ 2 ≤
      81 / 4 * ∑ i, x i * ‖dirStep 6 1 (e i) φ‖ ^ 2 := by
  obtain ⟨y, β, T, h, hT, ha⟩ := quadratic_representation hφ
  have he : (∫ ξ, ‖normalizedHarmonic u ξ‖ * φ ξ ∂μ) =
      ∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), T ξ⟫ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ha] with ξ hξ
    rw [hξ]
  rw [he]
  refine (sq_integral_norm_mul_quadratic_le (normalizedHarmonic u) hT.symm
    (hT.sum_inner_apply e)).trans (le_of_eq ?_)
  have ht (i) : Integrable (fun ξ : 𝕊 => x i * ⟪e i, T ξ⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      (continuous_const.mul ((continuous_const.inner
        (T.continuous.comp continuous_subtype_val)).pow 2))
  simp_rw [normSq_normalizedHarmonic_eq hF hs]
  rw [integral_finsetSum _ fun i _ => ht i, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hT.normSq_dirStep_one ha]
  simp_rw [← hT.symm (e i), real_inner_comm _ (T (e i)), sq]
  rw [sphere_inner_moment 6, real_inner_self_eq_norm_sq]
  norm_num
  ring

end HarmonicMap
