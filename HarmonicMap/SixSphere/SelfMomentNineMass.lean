module

public import HarmonicMap.SixSphere.SelfMomentNineApply
public import HarmonicMap.SixSphere.SelfMomentNineSkew
public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.NormNum

/-!
# Full mass bound for the skew and scalar multiplier

III.3E.5, `main.tex` lines 13373–13394. Combine the pointwise
bound on the six strong rows with Cauchy–Schwarz on the final
row, and integrate their sum on the sphere.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem moment_nine_last {z : Fin 6 → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1)
    (t : Fin 6 → ℝ) {g : ℝ} (hg : 64 ≤ g ^ 2) (y : ℝ) :
    (8 * (∑ i, z i * t i) * y) ^ 2 ≤ g ^ 2 * (∑ i, t i ^ 2) * y ^ 2 := by
  have ht : 0 ≤ ∑ i, t i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h : (∑ i, z i * t i) ^ 2 ≤ ∑ i, t i ^ 2 :=
    (sum_mul_sq_le_sq_mul_sq univ z t).trans ((mul_le_mul_of_nonneg_right hz ht).trans
      (one_mul _).le)
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num; exact hg) h (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

private theorem moment_nine_integral (U : Fin 7 → 𝓛) :
    selfOddMass U = ∫ ξ, ∑ r, U r ξ ^ 2 ∂μ := by
  rw [integral_finsetSum _ fun r _ => (Lp.memLp (U r)).integrable_sq]
  refine sum_congr rfl fun i _ => ?_
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl
    Filter.EventuallyEq.rfl]
  simp only [sq]

/-- The skew part combined with the scalar 8t has operator norm at most |g|T. -/
theorem self_moment_nine_mass (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {g : ℝ} (hg : 64 ≤ g ^ 2) (t : Fin 6 → ℝ) (U : Fin 7 → 𝓛) :
    selfOddMass (selfMomentAction e g t U) ≤ g ^ 2 * (∑ i, t i ^ 2) * selfOddMass U := by
  have hi (V : Fin 7 → 𝓛) : Integrable (fun ξ => ∑ r, V r ξ ^ 2) μ :=
    integrable_finsetSum _ fun r _ => (Lp.memLp (V r)).integrable_sq
  rw [moment_nine_integral, moment_nine_integral U, ← integral_const_mul]
  refine integral_mono_ae (hi _) ((hi U).const_mul _) ?_
  filter_upwards [self_moment_nine_apply e g t U] with ξ h
  let z := fun i : Fin 6 => ⟪(ξ : 𝔼), e i.castSucc⟫
  have hz : ∑ i, z i ^ 2 ≤ 1 := by
    have hn := e.sum_sq_inner_left (ξ : 𝔼)
    rw [Fin.sum_univ_castSucc, mem_sphere_zero_iff_norm.mp ξ.2, one_pow] at hn
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hn.le
  obtain ⟨h₁, h₂⟩ := h
  simp only [Fin.sum_univ_castSucc (n := 6), h₁, h₂, mul_add]
  exact add_le_add (self_moment_nine_skew hz t (fun i => U i.castSucc ξ) hg)
    (moment_nine_last hz t hg _)

end HarmonicMap
