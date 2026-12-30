module

public import HarmonicMap.Defs.ComparisonCore
public import HarmonicMap.SixSphere.SelfDiagonal
import HarmonicMap.SixSphere.MatchedTest

/-!
# The diagonal current in (ZA)

`main.tex` III.1.13. The correction map includes the factor `1 / √s`.
For a single nonzero coefficient both vectors in its exterior product
lie on the same line.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Apply the diagonal bound from (6) to the normalized correction in (ZA). -/
theorem self_z_current {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (T : TestCoeffs) :
    let W := corrMap u e T
    let I := ∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂(sphereMeasure 𝔼)
    let S := ∑ i, x i * T.p i
    let J := fun i => -(α i ^ 2) / 7 + ∑' j : ℕ, ((j : ℝ) + 7) *
      harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
    I ≤ firstHarmonicMass u * S ^ 2 / 7 + ∑ i, x i * T.p i ^ 2 * J i := by
  intro W I S J
  let z := fun i => T.p i * ((√(firstHarmonicMass u))⁻¹ * α i)
  have hW (i : Fin 7) : W (e i) = z i • f i := by
    unfold W
    rw [corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul,
      normalizedHarmonic, smul_apply, hA, smul_smul, smul_smul, mul_assoc]
  have hz (i : Fin 7) : z i ^ 2 = x i * T.p i ^ 2 := by
    dsimp only [z]
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hs.le, self_axis_sq hF hA]
    field_simp
  have hsum : ∑ i, α i * z i = √(firstHarmonicMass u) * S := by
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [z]
    field_simp
    rw [Real.sq_sqrt hs.le, self_axis_sq hF hA]
    ring
  refine (self_diagonal_current_le hu hA hW).trans (le_of_eq ?_)
  rw [hsum, mul_pow, Real.sq_sqrt hs.le]
  simp only [hz, J]

/-- For a single active axis the current in (ZA) vanishes pointwise. -/
theorem self_z_current_single {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    (T : TestCoeffs) (h : ∃ i, ∀ j, j ≠ i → T.p j = 0) :
    let W := corrMap u e T
    let I := ∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂(sphereMeasure 𝔼)
    I = 0 := by
  intro W I
  obtain ⟨i, hi⟩ := h
  have hW (v : 𝔼) : W v = (T.p i * ⟪e i, v⟫) • normalizedHarmonic u (e i) := by
    unfold W corrMap sourceDiag
    rw [Finset.sum_eq_single i]
    · rw [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_smul, map_smul]
    · intro j _ hj
      rw [hi j hj, zero_smul]
    · exact fun h => absurd (Finset.mem_univ i) h
  have hzero (ξ : 𝔼) : currentPairing (d := 6) u (fun ζ => W ζ) W ξ = 0 := by
    unfold currentPairing
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [hW, real_inner_smul_right]
    ring
  simp only [I, hzero, integral_zero]

end HarmonicMap
