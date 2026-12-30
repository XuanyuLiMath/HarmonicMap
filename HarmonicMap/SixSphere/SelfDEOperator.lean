module

public import HarmonicMap.SixSphere.StressFrame
import HarmonicMap.SixSphere.QuadraticLength
import HarmonicMap.Link.ArrayLinear
import Mathlib.Tactic.Ring

/-!
# The diagonal operator in the refined mean estimate

III.3A.1, `main.tex` lines 11806–11875. Apply the trace-free
quadratic estimate to the diagonal part in the singular frame.
The linear second moment then uses just the diagonal coefficients.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

/-- A trace-free diagonal operator in the singular frame has the weighted
length pairing bound required in (EM2). -/
theorem self_de_operator {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (d : Fin 7 → ℝ) (hd : ∑ i, d i = 0) :
    ∃ P : 𝔼 →L[ℝ] 𝔼, (∀ i, P (e i) = d i • e i) ∧
      64 * (∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), P ξ⟫ ∂μ) ^ 2 ≤
        1 / 7 * ∑ i, x i * d i ^ 2 := by
  refine ⟨sourceDiag e d, sourceDiag_apply_basis e d, ?_⟩
  have hsym (v w : 𝔼) : ⟪sourceDiag e d v, w⟫ = ⟪v, sourceDiag e d w⟫ := by
    rw [sourceDiag_apply, sourceDiag_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm v (e i)]
    ring
  have htr : ∑ i, ⟪sourceDiag e d (e i), e i⟫ = 0 := by
    simpa only [sourceDiag_apply_basis, real_inner_smul_left, e.inner_eq_one, mul_one] using hd
  refine (sq_integral_norm_mul_quadratic_le (normalizedHarmonic u) hsym htr).trans (le_of_eq ?_)
  let L := (normalizedHarmonic u).comp (sourceDiag e d)
  have hL (i : Fin 7) : ‖L (e i)‖ ^ 2 = x i * d i ^ 2 := by
    unfold L
    rw [ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, normSq_normalizedHarmonic_basis hF hs, mul_comm]
  change (∫ ξ, ‖L ξ‖ ^ 2 ∂μ) = _
  rw [integral_normSq_clm (d := 6) L e]
  simp only [hL]
  norm_num
  ring

end HarmonicMap
