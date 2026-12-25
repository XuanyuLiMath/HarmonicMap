module

public import HarmonicMap.Defs.SixSphereComparison
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Link.Hessian

/-!
# Inputs of the first reductions

`main.tex` lines 1500–1505 and 1707–1718: the trivial bound `D_f = 12.25 r` for the linear
functions, and the mean length `μ ∈ (0, 1]`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The trivial linear bound `D_f = 12.25 r`: for `r ≥ 2` the subtracted energy term is
nonnegative (`main.tex` lines 1502-1505). -/
theorem isLinearBound_trivial {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} {r : ℝ} (hr : 2 ≤ r) :
    IsLinearBound u r (12.25 * r) := by
  intro b
  have hJ : 0 ≤ ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : EuclideanSpace ℝ (Fin 7)), b⟫ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) :=
    integral_nonneg fun ξ => mul_nonneg (gradNormSq_nonneg _ _) (sq_nonneg _)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ r - 2) hJ]

/-- The first-length `φ(ξ) = √(∑ x_i ξ_i²)` is continuous on the sphere. -/
theorem continuous_firstLength (x : Fin 7 → ℝ) :
    Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) := by
  unfold firstLength
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
    continuous_const.mul
      ((((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).continuous).comp
        continuous_subtype_val).pow 2))

/-- For `x_i ≥ 0`, `x_i ≤ 2.6`, `∑ x_i = 7`, the length mean `μ = ∫ φ` is in `(0, 1]`
(`main.tex` appendix II.C). -/
theorem lengthMean_bounds {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hX : ∀ i, x i ≤ 2.6)
    (hsum : ∑ i, x i = 7) : 0 < lengthMean x ∧ lengthMean x ≤ 1 := by
  set μ := sphereMeasure (EuclideanSpace ℝ (Fin 7)) with hμ
  have hcφ := continuous_firstLength x
  have iφ : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      firstLength x (ξ : EuclideanSpace ℝ (Fin 7))) μ := integrable_sphere_of_continuous 6 _ hcφ
  have iφ2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (hcφ.pow 2)
  -- pointwise `φ² = ∑ x_j ξ_j²`
  have hsq : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) ^ 2
        = ∑ j, x j * (ξ : EuclideanSpace ℝ (Fin 7)) j ^ 2 := fun ξ => by
    rw [firstLength, Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (sq_nonneg _))]
  -- `∫ ξ_j² = 1/7`
  have hmom : ∀ j : Fin 7, ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      (ξ : EuclideanSpace ℝ (Fin 7)) j ^ 2 ∂μ = 1 / 7 := fun j => by
    have h := sphere_inner_moment 6 (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j 1)
    have hjj : (⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single j 1⟫ : ℝ) = 1 := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [hjj] at h
    rw [show (1 : ℝ) / 7 = 1 / ((6 : ℕ) + 1) from by norm_num, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp [EuclideanSpace.inner_single_right, pow_two]
  -- `∫ φ² = 1`
  have hintsq : ∫ ξ, firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) ^ 2 ∂μ = 1 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hsq)]
    have hint : ∀ j : Fin 7, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
        x j * (ξ : EuclideanSpace ℝ (Fin 7)) j ^ 2) μ := fun j =>
      (integrable_sphere_of_continuous 6 _
        ((((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).continuous).comp
          continuous_subtype_val).pow 2)).const_mul _
    rw [integral_finsetSum _ fun j _ => hint j]
    simp_rw [integral_const_mul, hmom]
    rw [← Finset.sum_mul, hsum]; norm_num
  -- pointwise bounds
  have hφnn : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      0 ≤ firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) := fun ξ => Real.sqrt_nonneg _
  have hub : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) ≤ 2 := fun ξ => by
    have hnormsq : ∑ j, (ξ : EuclideanSpace ℝ (Fin 7)) j ^ 2 = 1 := by
      have h0 := mem_sphere_zero_iff_norm.mp ξ.2
      have h2 := EuclideanSpace.real_norm_sq_eq (ξ : EuclideanSpace ℝ (Fin 7))
      rw [h0, one_pow] at h2; exact h2.symm
    have hle : firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) ^ 2 ≤ 2.6 := by
      rw [hsq]
      calc ∑ j, x j * (ξ : EuclideanSpace ℝ (Fin 7)) j ^ 2
          ≤ ∑ j, 2.6 * (ξ : EuclideanSpace ℝ (Fin 7)) j ^ 2 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hX j) (sq_nonneg _)
        _ = 2.6 := by rw [← Finset.mul_sum, hnormsq]; norm_num
    nlinarith [hle, sq_nonneg (firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) - 2)]
  constructor
  · -- `μ ≥ ∫ φ²/2 = 1/2 > 0`
    have hlow : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) ^ 2 / 2
          ≤ firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) := fun ξ => by
      nlinarith [hub ξ, hφnn ξ]
    have hmono : (∫ ξ, firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) ^ 2 / 2 ∂μ)
        ≤ lengthMean x :=
      integral_mono (iφ2.div_const 2) iφ (fun ξ => hlow ξ)
    rw [integral_div, hintsq] at hmono
    linarith [hmono]
  · -- `μ ≤ ∫ (1+φ²)/2 = 1`
    have hhigh : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        firstLength x (ξ : EuclideanSpace ℝ (Fin 7))
          ≤ (1 + firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) ^ 2) / 2 := fun ξ => by
      nlinarith [sq_nonneg (firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) - 1)]
    have hmono : lengthMean x
        ≤ ∫ ξ, (1 + firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) ^ 2) / 2 ∂μ :=
      integral_mono iφ ((integrable_const 1).add iφ2 |>.div_const 2) (fun ξ => hhigh ξ)
    have hval : ∫ ξ, (1 + firstLength x (ξ : EuclideanSpace ℝ (Fin 7)) ^ 2) / 2 ∂μ = 1 := by
      rw [integral_div, integral_add (integrable_const 1) iφ2, integral_const, hintsq]
      simp [probReal_univ]
    rw [hval] at hmono
    exact hmono

end HarmonicMap
