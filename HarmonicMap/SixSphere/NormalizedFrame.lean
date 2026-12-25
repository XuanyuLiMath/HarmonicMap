module

public import HarmonicMap.Defs.SixSphere
public import HarmonicMap.Link.ArrayLinear

/-!
# The normalized first harmonic in a singular frame

`main.tex` Part II, lines 853–856 and 896–898. In a singular frame `e` of `A = firstHarmonic u`,
the normalized first harmonic `V = A / √s` has `⟨V e_i, V e_j⟩ = x_i δ_ij` with `x_i ≥ 0` and
`∑ x_i = 7` (the trace `AᵗA / s = 7`).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- In a singular frame of `A = firstHarmonic u` with `s = firstHarmonicMass u > 0`, the normalized
first harmonic `V = A / √s` satisfies `⟨V e_i, V e_j⟩ = x_i δ_ij`, the eigenvalues `x_i` are
nonnegative, and `∑ x_i = 7`. -/
theorem normalized_frame {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    (∀ i j, ⟪normalizedHarmonic u (e i), normalizedHarmonic u (e j)⟫ = if i = j then x i else 0)
      ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 := by
  have hsq : √(firstHarmonicMass u) * √(firstHarmonicMass u) = firstHarmonicMass u :=
    Real.mul_self_sqrt hs.le
  have hinv : (√(firstHarmonicMass u))⁻¹ * (√(firstHarmonicMass u))⁻¹
      * firstHarmonicMass u = 1 := by
    field_simp
    rw [Real.sq_sqrt hs.le]
  have hVij : ∀ i j, ⟪normalizedHarmonic u (e i), normalizedHarmonic u (e j)⟫
      = if i = j then x i else 0 := by
    intro i j
    rw [normalizedHarmonic, smul_apply, smul_apply,
      real_inner_smul_left, real_inner_smul_right, hF.inner_firstHarmonic i j]
    split_ifs with h
    · rw [show (√(firstHarmonicMass u))⁻¹ * ((√(firstHarmonicMass u))⁻¹
            * (firstHarmonicMass u * x i))
          = ((√(firstHarmonicMass u))⁻¹ * (√(firstHarmonicMass u))⁻¹ * firstHarmonicMass u) * x i
          from by ring, hinv, one_mul]
    · rw [mul_zero, mul_zero]
  refine ⟨hVij, fun i => ?_, ?_⟩
  · have h := hVij i i
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
    rw [← h]; positivity
  · have hAe : ∀ i, firstHarmonicMass u * x i = ‖firstHarmonic u (e i)‖ ^ 2 := fun i => by
      have h := hF.inner_firstHarmonic i i
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
      exact h.symm
    have hsum : ∑ i, ‖firstHarmonic u (e i)‖ ^ 2 = 7 * firstHarmonicMass u := by
      have h := integral_normSq_clm (d := 6) (firstHarmonic u) e
      rw [firstHarmonicMass, h]
      push_cast; ring
    have key : firstHarmonicMass u * (∑ i, x i) = firstHarmonicMass u * 7 := by
      rw [Finset.mul_sum]
      simp only [hAe]
      rw [hsum]; ring
    exact mul_left_cancel₀ hs.ne' key

end HarmonicMap
