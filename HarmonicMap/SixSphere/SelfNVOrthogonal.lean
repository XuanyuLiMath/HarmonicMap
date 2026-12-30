module

public import HarmonicMap.Defs.SelfNT
import HarmonicMap.SixSphere.SelfMEAction
import HarmonicMap.SixSphere.SelfOCFiveOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal inputs in the skew bound (FI22)

III.7D.2 of `main.tex`. Orthogonality eliminates the scalar matrix,
so the trace-free projection estimate applies to every symmetric matrix.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The symmetric projection gains a factor of one half in squared norm. -/
theorem self_nv_orthogonal (S : 𝕄) (hs : Sᵀ = S) (a b : 𝔽) (ho : ⟪a, b⟫ = 0) :
    2 * ⟪toEuclideanLin S a, b⟫ ^ 2 ≤ ‖S‖ ^ 2 * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  let R := S - (S.trace / 6) • (1 : 𝕄)
  have hr : Rᵀ = R := by
    unfold R
    rw [transpose_sub, transpose_smul, transpose_one, hs]
  have hz : R.trace = 0 := by
    unfold R
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  have h := self_oc_five_symm b a R hr hz
  have hid : toEuclideanLin (1 : 𝕄) = LinearMap.id := Matrix.toLpLin_one 2
  unfold R at h
  rw [self_ak_center, map_sub, map_smul, hid, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_sub_right, real_inner_smul_right, real_inner_comm a b, ho,
    mul_zero, sub_zero, real_inner_comm (toEuclideanLin S a) b] at h
  linarith only [h, sq_nonneg (S.trace * ‖a‖ * ‖b‖)]

/-- A skew matrix has operator norm at most its Frobenius norm divided by √2. -/
theorem self_nv_skew_sq (N : 𝕄) (hn : Nᵀ = -N) (a : 𝔽) :
    2 * ‖toEuclideanLin N a‖ ^ 2 ≤ ‖N‖ ^ 2 * ‖a‖ ^ 2 := by
  have h := (self_me_action a 0 0 N (by simp) (by simp) hn).2.2
  rwa [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)] at h

/-- The repeated input in the shifted skew product gives the factor one half. -/
theorem self_nv_pure (S N : 𝕄) (hs : Sᵀ = S) (hn : Nᵀ = -N) (a : 𝔽) :
    |selfNTShift S N a a| ≤ ‖S‖ * ‖N‖ * ‖a‖ ^ 2 / 2 := by
  have ho : ⟪a, toEuclideanLin N a⟫ = 0 := by
    have h := LinearMap.adjoint_inner_left (toEuclideanLin N) a a
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      hn, map_neg, LinearMap.neg_apply, inner_neg_left, real_inner_comm a] at h
    linarith only [h]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, selfNTShift, real_inner_comm]
  linarith only [self_nv_orthogonal S hs a _ ho,
    mul_le_mul_of_nonneg_left (self_nv_skew_sq N hn a) (sq_nonneg (‖S‖ * ‖a‖))]

end HarmonicMap
