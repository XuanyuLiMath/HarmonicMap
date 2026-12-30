module

public import HarmonicMap.Defs.SelfNI
import HarmonicMap.SixSphere.SelfLURaise
import HarmonicMap.SixSphere.SelfOCFiveOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric matrix remainders in (FI17)

III.7B.8 of `main.tex`. Use the trace-free projection of the elementary
tensor for the linear row and (EV8) for the two other angular products.
-/

open Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The elementary tensor tested against a symmetric trace-free matrix. -/
theorem self_ns_sym (T : 𝕄) (ht : Tᵀ = T) (hz : T.trace = 0) (a b : 𝔽) :
    |⟪a, toEuclideanLin T b⟫| ≤ 0.913 * ‖T‖ * ‖a‖ * ‖b‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [self_oc_five_symm a b T ht hz,
    mul_le_mul_of_nonneg_right (self_oc_five_inner a b) (sq_nonneg ‖T‖),
    sq_nonneg (‖T‖ * ‖a‖ * ‖b‖)]

private theorem ns_products (S T : 𝕄) (hs : Sᵀ = S) (h0 : S.trace = 0)
    (ht : Tᵀ = T) (hz : T.trace = 0) (a b : 𝔽) :
    ⟪selfLARaise T a, selfLARaise S b⟫ = selfNIRaise S T a b ∧
      (∑ i, ⟪selfLATangent T a i, selfLATangent S b i⟫) = selfNITangent S T a b := by
  unfold selfNIRaise selfNITangent
  rw [real_inner_comm (toEuclideanLin T b) (toEuclideanLin S a),
    real_inner_comm (toEuclideanLin T a) (toEuclideanLin S b)]
  exact self_la_ev_symmetric T S ht hz hs h0 a b

private theorem ns_bound (S T : 𝕄) (a b : 𝔽) {c d : ℝ} (hc : 0 ≤ c) (hd : c * ‖S‖ ≤ d) :
    (c * ‖T‖ ^ 2 * ‖a‖ ^ 2) * (c * ‖S‖ ^ 2 * ‖b‖ ^ 2) ≤
      (d * ‖T‖ * ‖a‖ * ‖b‖) ^ 2 := by
  calc
    _ = (c * ‖S‖ * ‖T‖ * ‖a‖ * ‖b‖) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)) 2

/-- Cauchy–Schwarz on the raising components gives the factor 0.0248. -/
theorem self_ns_raise (S T : 𝕄) (hs : Sᵀ = S) (h0 : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) (ht : Tᵀ = T) (hz : T.trace = 0) (a b : 𝔽) :
    |selfNIRaise S T a b| ≤ 0.0248 * ‖T‖ * ‖a‖ * ‖b‖ := by
  rw [← (ns_products S T hs h0 ht hz a b).1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul (self_lu_raise T ht hz a) (self_lu_raise S hs h0 b)
    (sq_nonneg _) (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity)] at hp
  exact ns_bound S T a b (c := 3 / 16) (by positivity) (by linarith only [hp])

private theorem ns_tangent_bound (T : 𝕄) (ht : Tᵀ = T) (hz : T.trace = 0) (a : 𝔽) :
    (∑ i, ‖selfLATangent T a i‖ ^ 2) ≤ 1 / 24 * ‖T‖ ^ 2 * ‖a‖ ^ 2 := by
  rw [(self_la_ec T 0 ht hz (by simp) a).2.1]
  linarith only [sq_nonneg ‖toEuclideanLin T a‖]

/-- Cauchy–Schwarz on the tangential components gives the factor 0.0055. -/
theorem self_ns_tangent (S T : 𝕄) (hs : Sᵀ = S) (h0 : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) (ht : Tᵀ = T) (hz : T.trace = 0) (a b : 𝔽) :
    |selfNITangent S T a b| ≤ 0.0055 * ‖T‖ * ‖a‖ * ‖b‖ := by
  rw [← (ns_products S T hs h0 ht hz a b).2]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun i _ => abs_real_inner_le_norm _ _).trans ?_)
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖selfLATangent T a i‖)
    (fun i => ‖selfLATangent S b i‖)).trans ?_
  refine (mul_le_mul (ns_tangent_bound T ht hz a) (ns_tangent_bound S hs h0 b)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity)] at hp
  exact ns_bound S T a b (c := 1 / 24) (by positivity) (by linarith only [hp])

end HarmonicMap
