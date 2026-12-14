module

public import HarmonicMap.Defs.Sphere
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Calculus.GradInner
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Calculus.Continuity
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Sphere.Parseval
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The second spherical-harmonic eigenvalue gap

`λ₂ = 2(d + 1)` (`main.tex` lines 324–339): a smooth field on `S^d` that is `L²`-orthogonal to
constants and to degree-one harmonics satisfies `∫ |∇g|² ≥ 2(d + 1) ∫ |g|²`.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- Scalar spectral gap above the first spherical harmonics on `S^d`: a smooth real function
orthogonal to constants and to linear forms has `∫ |∇g|² ≥ 2(d + 1) ∫ g²`. -/
theorem spectral_gap_scalar (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    2 * ((d : ℝ) + 1) * ∫ ξ, ‖g ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ ∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- `L²`-Parseval scaled by `2(d+1)`: `HasSum (j ↦ 2(d+1) · ‖Π_j g‖²) (2(d+1) · ∫ g²)`.
  have hsum_l2 := (sphere_l2_parseval d g hg).mul_left (2 * ((d : ℝ) + 1))
  -- Dirichlet-Parseval: `HasSum (j ↦ λ_j · ‖Π_j g‖²) (∫ |∇ homExt g|²)`.
  have hsum_dir := sphere_dirichlet_parseval d g hg
  -- Compare the two sums termwise and conclude.
  refine hasSum_le ?_ hsum_l2 hsum_dir
  intro j
  rcases j with _ | _ | n
  · -- `j = 0`: the degree-0 component vanishes (orthogonality to constants).
    simp [harmonicComponentSq_zero_eq_zero d g hg h0]
  · -- `j = 1`: the degree-1 component vanishes (orthogonality to linear forms).
    simp [harmonicComponentSq_one_eq_zero d g hg h1]
  · -- `j ≥ 2`: `λ_j ≥ 2(d+1)` and the component energy is nonnegative.
    exact mul_le_mul_of_nonneg_right (sphericalEigenvalue_ge d (j := n + 1 + 1) (by omega))
      (harmonicComponentSq_nonneg d (n + 1 + 1) g)

/-- Spectral gap above the first spherical harmonics on `S^d`. -/
theorem spectral_gap (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    2 * ((d : ℝ) + 1) * ∫ ξ, ‖g ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ ∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Smoothness of each scalar component `ξ ↦ ⟪g ξ, bᵢ⟫` off the origin.
  have hgi : ∀ i, ContDiffOn ℝ ∞
      (homExt (fun y => ⟪g y, stdOrthonormalBasis ℝ F i⟫)) ({0}ᶜ) :=
    fun i => ContDiffOn.inner ℝ hg contDiffOn_const
  -- The restriction of `g` to the sphere is continuous, hence integrable.
  have hgcont : Continuous
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ↑ξ) :=
    continuous_sphere_restrict hg.continuousOn
  have hgint : Integrable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ↑ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hgcont
  -- Orthogonality to constants transfers to each component through `innerSL`.
  have h0i : ∀ i, ∫ ξ, (⟪g ↑ξ, stdOrthonormalBasis ℝ F i⟫ : ℝ)
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
    intro i
    calc ∫ ξ, (⟪g ↑ξ, stdOrthonormalBasis ℝ F i⟫ : ℝ)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = ∫ ξ, (innerSL ℝ (stdOrthonormalBasis ℝ F i)) (g ↑ξ)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
          integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
            simp only [innerSL_apply_apply]; exact real_inner_comm _ _)
      _ = (innerSL ℝ (stdOrthonormalBasis ℝ F i))
            (∫ ξ, g ↑ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :=
          ContinuousLinearMap.integral_comp_comm _ hgint
      _ = (innerSL ℝ (stdOrthonormalBasis ℝ F i)) 0 := by rw [h0]
      _ = 0 := map_zero _
  -- Orthogonality to linear forms transfers to each component likewise.
  have h1i : ∀ (i) (a : EuclideanSpace ℝ (Fin (d + 1))),
      ∫ ξ, ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫
          • (⟪g ↑ξ, stdOrthonormalBasis ℝ F i⟫ : ℝ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
    intro i a
    have haint : Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ↑ξ)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _
        ((continuous_subtype_val.inner continuous_const).smul hgcont)
    calc ∫ ξ, ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫
              • (⟪g ↑ξ, stdOrthonormalBasis ℝ F i⟫ : ℝ)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = ∫ ξ, (innerSL ℝ (stdOrthonormalBasis ℝ F i))
              (⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ↑ξ)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
          integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
            simp only [innerSL_apply_apply, real_inner_smul_right, smul_eq_mul]
            rw [real_inner_comm (g ↑ξ) (stdOrthonormalBasis ℝ F i)])
      _ = (innerSL ℝ (stdOrthonormalBasis ℝ F i))
            (∫ ξ, ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ↑ξ
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :=
          ContinuousLinearMap.integral_comp_comm _ haint
      _ = (innerSL ℝ (stdOrthonormalBasis ℝ F i)) 0 := by rw [h1]
      _ = 0 := map_zero _
  -- The scalar spectral gap applied to each component.
  have hcomp : ∀ i, 2 * ((d : ℝ) + 1)
        * ∫ ξ, ‖(⟪g ↑ξ, stdOrthonormalBasis ℝ F i⟫ : ℝ)‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ ∫ ξ, gradNormSq (homExt (fun y => ⟪g y, stdOrthonormalBasis ℝ F i⟫)) ↑ξ
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun i => spectral_gap_scalar d (fun y => ⟪g y, stdOrthonormalBasis ℝ F i⟫)
      (hgi i) (h0i i) (h1i i)
  -- Each component `L²` density is integrable on the sphere.
  have hintnorm : ∀ i, Integrable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖(⟪g ↑ξ, stdOrthonormalBasis ℝ F i⟫ : ℝ)‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun i => integrable_sphere_of_continuous d _
      (((hgcont.inner continuous_const).norm).pow 2)
  -- Each component Dirichlet density is integrable on the sphere.
  have hintgrad : ∀ i, Integrable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        gradNormSq (homExt (fun y => ⟪g y, stdOrthonormalBasis ℝ F i⟫)) ↑ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro i
    have hint := integrable_sphere_of_continuousOn d _
      (continuousOn_gradInner (hgi i) (hgi i) isOpen_compl_singleton)
    exact hint.congr (Filter.Eventually.of_forall fun ξ =>
      gradInner_self (homExt (fun y => ⟪g y, stdOrthonormalBasis ℝ F i⟫)) ↑ξ)
  -- `homExt g` is differentiable at every point of the sphere.
  have hdiff : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      DifferentiableAt ℝ (homExt g) ↑ξ := fun ξ =>
    (hg.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using ne_zero_of_mem_unit_sphere ξ))
  -- Expand the `L²` norm over the orthonormal basis of the target.
  have hLHS : ∫ ξ, ‖g ↑ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∑ i, ∫ ξ, ‖(⟪g ↑ξ, stdOrthonormalBasis ℝ F i⟫ : ℝ)‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hintnorm i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    exact (OrthonormalBasis.sum_sq_norm_inner_left (stdOrthonormalBasis ℝ F) (g ↑ξ)).symm
  -- Split the Dirichlet density componentwise.
  have hRHS : ∫ ξ, gradNormSq (homExt g) ↑ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∑ i, ∫ ξ, gradNormSq (homExt (fun y => ⟪g y, stdOrthonormalBasis ℝ F i⟫)) ↑ξ
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hintgrad i)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    exact gradNormSq_homExt_eq_sum_inner g ↑ξ (hdiff ξ)
  -- Assemble: sum the per-component gaps.
  rw [hLHS, hRHS, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hcomp i

end HarmonicMap
