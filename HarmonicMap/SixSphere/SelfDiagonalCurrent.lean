module

public import HarmonicMap.Link.ArrayCurrent

/-!
# The diagonal current term in III.1.5

The contribution of the first harmonic splits into the square of the trace
and a diagonal correction. The remaining degrees give the weighted component
masses appearing in the coefficients `D_i` of (DI).
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α z : Fin 7 → ℝ} {Z : 𝔼 →L[ℝ] 𝔼}

/-- Scaling a target vector scales the mass in each degree by the square. -/
private theorem diagonal_component_scale (hu : IsSmoothLink 6 6 u) (b : 𝔼) (a : ℝ) (j : ℕ) :
    harmonicComponentSq 6 j (fun ξ => ⟪u ξ, a • b⟫) =
      a ^ 2 * harmonicComponentSq 6 j (fun ξ => ⟪u ξ, b⟫) := by
  have h : harmonicProj 6 j (fun ξ => ⟪u ξ, a • b⟫) =
      a • harmonicProj 6 j (fun ξ => ⟪u ξ, b⟫) := by
    rw [harmonicProj_inner_const j hu.contDiffOn, harmonicProj_inner_const j hu.contDiffOn]
    simp only [Finset.smul_sum, PiLp.smul_apply, smul_eq_mul, smul_smul]
  rw [harmonicComponentSq_eq_normSq, harmonicComponentSq_eq_normSq, h, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]

/-- Convergence of each component series with the upper current weight. -/
private theorem diagonal_current_summable (hu : IsSmoothLink 6 6 u) (b : 𝔼) :
    Summable fun j : ℕ => ((j : ℝ) + (6 : ℕ) + 1) *
      harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, b⟫) := by
  have hg : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) {0}ᶜ :=
    ContDiffOn.inner ℝ hu.contDiffOn contDiffOn_const
  have h := (summable_mul_harmonicComponentSq (d := 6) hg).add
    ((sphere_l2_parseval 6 _ hg).summable.mul_left 5)
  refine ((summable_nat_add_iff 2).mpr h).congr fun j => ?_
  push_cast
  ring

/-- Split the higher degrees into the seven target components. -/
private theorem diagonal_current_tail (hu : IsSmoothLink 6 6 u)
    (hZ : ∀ i, Z (e i) = z i • f i) :
    (∑' j : ℕ, ((j : ℝ) + (6 : ℕ) + 1) *
        ∑ i, harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, Z (e i)⟫)) =
      ∑ i, z i ^ 2 * ∑' j : ℕ, ((j : ℝ) + 7) *
        harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫) := by
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun i _ => diagonal_current_summable hu (Z (e i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [hZ, diagonal_component_scale hu]
  push_cast
  ring

private theorem diagonal_current_collect (α z w : Fin 7 → ℝ) :
    ((∑ i, α i * z i) ^ 2 - ∑ i, z i ^ 2 * α i ^ 2) / ((6 : ℕ) + 1 : ℝ) +
        (∑ i, z i ^ 2 * w i) =
      (∑ i, α i * z i) ^ 2 / 7 + ∑ i, z i ^ 2 * (-(α i ^ 2) / 7 + w i) := by
  have h : (∑ i, z i ^ 2 * (-(α i ^ 2) / 7 + w i)) =
      -(∑ i, z i ^ 2 * α i ^ 2) / 7 + ∑ i, z i ^ 2 * w i := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  push_cast
  ring

/-- **III.1.5, (DI).** The current upper bound (6) in the two orthonormal bases
diagonalizing `A` and `Z`. No axis needs to be nonzero. -/
theorem self_diagonal_current_le (hu : IsSmoothLink 6 6 u)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (hZ : ∀ i, Z (e i) = z i • f i) :
    ∫ ξ, currentPairing (d := 6) u (fun ζ => Z ζ) Z ξ ∂(sphereMeasure 𝔼) ≤
      (∑ i, α i * z i) ^ 2 / 7 + ∑ i, z i ^ 2 * (-(α i ^ 2) / 7 +
        ∑' j : ℕ, ((j : ℝ) + 7) * harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)) := by
  have hdiag : ∀ i, ⟪firstHarmonic u (e i), Z (e i)⟫ = α i * z i := fun i => by
    rw [hA, hZ, real_inner_smul_left, real_inner_smul_right, f.inner_eq_ite, ite_eq_left rfl,
      mul_one]
  have hdouble : ∑ i, ∑ j, ⟪firstHarmonic u (e i), Z (e j)⟫ *
      ⟪firstHarmonic u (e j), Z (e i)⟫ = ∑ i, z i ^ 2 * α i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [hdiag]
      ring
    · intro j _ hj
      rw [hA i, hZ j, real_inner_smul_left, real_inner_smul_right, f.inner_eq_zero hj.symm,
        mul_zero, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h
  refine (integral_currentPairing_clm_bounds (d := 6) hu.contDiffOn Z e).2.trans (le_of_eq ?_)
  rw [hdouble, Finset.sum_congr rfl (fun i _ => hdiag i), diagonal_current_tail hu hZ]
  exact diagonal_current_collect α z _

end HarmonicMap
