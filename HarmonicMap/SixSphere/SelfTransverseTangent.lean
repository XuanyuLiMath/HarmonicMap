module

public import HarmonicMap.SixSphere.SelfTransverseMem
public import HarmonicMap.SixSphere.SelfTransverseContract
public import HarmonicMap.SixSphere.SelfModeOrthogonality
import HarmonicMap.SixSphere.SelfChainInner
import Mathlib.Tactic.Positivity

/-!
# Normalization of the tangential coordinate in (TM)

III.2C.3, `main.tex` lines 11380–11440. The projection left over
after raising and lowering has exactly the missing squared mass.
Consequently a zero coefficient means the entire residual vanishes.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


/-- The tangential weight is positive on every chain of positive starting degree. -/
theorem self_transverse_pos (i : ℕ) {p : ℕ} (hp : 0 < p) : 0 < selfTransverseN i p := by
  unfold selfTransverseN
  positivity

/-- The normalized coordinate still has zero contraction. -/
theorem self_transverse_tangent {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfModeContract (selfChainTangent a i p x) = 0 := by
  have hs (r : ℝ) (b : Fin 6 → 𝓛) :
      selfModeContract (r • b) = r • selfModeContract b := by
    simp only [selfModeContract, Pi.smul_apply, map_smul, smul_sum]
  rw [selfChainTangent, hs, self_transverse_contract ha hp hx, smul_zero]

/-- Axial component of the normalized residual. -/
theorem self_transverse_axis_tangent {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfModeAxis a (selfChainTangent a i p x) =
      selfTransverseN i p • selfChainLift a p i x := by
  have hs (r : ℝ) (b : Fin 6 → 𝓛) :
      selfModeAxis a (r • b) = r • selfModeAxis a b := by
    simp only [selfModeAxis, Pi.smul_apply, smul_sum, smul_comm r]
  rw [selfChainTangent, hs, self_transverse_axis_residual ha hp hx, smul_smul, sq]
  by_cases h : selfTransverseN i p = 0
  · simp [h]
  · rw [inv_mul_cancel_left₀ h]

/-- The exact mass remaining after removing both scalar projections. -/
theorem self_transverse_mass {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    ∑ k, ‖selfChainResidual a i p x k‖ ^ 2 = selfTransverseN i p ^ 2 * ‖x‖ ^ 2 := by
  have h := self_transverse_residual_pair (self_transverse_residual_mem hp hx)
    (self_transverse_contract ha hp hx) a p x
  rw [self_transverse_axis_residual ha hp hx, real_inner_smul_right,
    self_chain_inner ha hp hp hx hx, ite_eq_left rfl] at h
  simpa only [real_inner_self_eq_norm_sq] using h

private theorem axial_reassemble (a b c d : Fin 6 → 𝓛)
    (h : c = a - (b + d)) : a = b + c + d := by
  rw [add_right_comm b c d, add_comm (b + d) c, h, sub_add_cancel]

/-- The axial expansion, with absent projections interpreted as zero. -/
theorem self_transverse_expansion {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    selfModeAxial a (selfChainLift a p i x) =
      selfTransverseA i p • selfChainRaise a i p x +
      selfTransverseN i p • selfChainTangent a i p x +
      selfTransverseL i p • selfChainLower a i p x := by
  have ht : selfTransverseN i p • selfChainTangent a i p x = selfChainResidual a i p x := by
    by_cases h : selfTransverseN i p = 0
    · have hz := self_transverse_mass ha hp hx
      rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hz
      rw [h, zero_smul]
      funext k
      have he := (sum_eq_zero_iff_of_nonneg fun j _ =>
        sq_nonneg ‖selfChainResidual a i p x j‖).mp hz k (mem_univ _)
      exact (norm_eq_zero.mp (sq_eq_zero_iff.mp he)).symm
    · rw [selfChainTangent, smul_smul, mul_inv_cancel₀ h, one_smul]
  exact axial_reassemble _ _ _ _ ht

/-- Nonzero tangential coordinates give isometric, mutually orthogonal copies of
the primitive subspaces. -/
theorem self_transverse_inner {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ} (hp : p ≤ i)
    (hr : r ≤ i) (hpos : 0 < p) {x y : 𝓛} (hx : x ∈ selfChainBase a p)
    (hy : y ∈ selfChainBase a r) :
    (∑ k, ⟪selfChainTangent a i p x k, selfChainTangent a i r y k⟫) =
      if p = r then ⟪x, y⟫ else 0 := by
  have h := self_transverse_residual_pair (self_transverse_tangent_mem hr hy)
    (self_transverse_tangent ha hr hy) a p x
  rw [self_transverse_axis_tangent ha hr hy, real_inner_smul_right,
    self_chain_inner ha hp hr hx hy] at h
  conv_lhs =>
    arg 2
    ext k
    rw [selfChainTangent, Pi.smul_apply, real_inner_smul_left]
  rw [← mul_sum, h]
  by_cases he : p = r
  · subst r
    rw [inv_mul_cancel_left₀ (self_transverse_pos i hpos).ne']
  · rw [ite_eq_right he, mul_zero, mul_zero]

end HarmonicMap
