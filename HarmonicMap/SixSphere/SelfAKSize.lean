module

public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.Defs.Sphere
import HarmonicMap.SixSphere.SelfAKFirst
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Ring

/-!
# Squared mass of the first angular mode

III.5A.1–2 of `main.tex`. The symmetric, skew and scalar summands
are orthogonal for the Frobenius pairing. The second moment on
the angular sphere gives the same norm for the normalized field.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The three coordinates of the first angular matrix have additive squared masses. -/
theorem self_ak_size (S N : 𝕄) (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    (h : ℝ) :
    ‖S + N - (h / Real.sqrt 6) • (1 : 𝕄)‖ ^ 2 = ‖S‖ ^ 2 + ‖N‖ ^ 2 + h ^ 2 := by
  have hn₀ : N.trace = 0 := by
    simpa only [mul_one] using self_ak_skew_trace 1 N transpose_one hn
  have hns : (N * Sᵀ).trace = 0 := by rw [hs, self_ak_skew_trace S N hs hn]
  have hsn : (S * Nᵀ).trace = 0 := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hns]
  have hm : ‖S + N‖ ^ 2 = ‖S‖ ^ 2 + ‖N‖ ^ 2 := by
    rw [← self_ak_trace]
    simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add, hns, hsn,
      self_ak_trace, add_zero, zero_add]
  have he (A : 𝕄) (ha : A.trace = 0) (t : ℝ) :
      ‖A - t • (1 : 𝕄)‖ ^ 2 = ‖A‖ ^ 2 + 6 * t ^ 2 := by
    rw [← self_ak_trace]
    simp only [transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one, trace_sub,
      self_ak_trace, trace_smul, trace_transpose, trace_one, Fintype.card_fin, smul_eq_mul, ha]
    push_cast
    ring
  rw [he (S + N) (by rw [trace_add, hs₀, hn₀, add_zero]), hm, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  ring

/-- The linear field normalized by √6 has squared angular mass equal to the matrix mass. -/
theorem self_ak_size_linear (P : 𝕄) :
    (∫ η : 𝕋, ‖Real.sqrt 6 • Matrix.toEuclideanLin P η‖ ^ 2 ∂σ) = ‖P‖ ^ 2 := by
  let R := fun i : Fin 6 => (WithLp.toLp 2 (P i) : 𝔽)
  have hR (i : Fin 6) (w : 𝔽) : ⟪w, R i⟫ = (Matrix.toEuclideanLin P w i : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  have hP : ‖P‖ ^ 2 = ∑ i, ‖R i‖ ^ 2 := by
    simp only [self_ak_frobenius, EuclideanSpace.real_norm_sq_eq]
    rfl
  have hi (i) : Integrable (fun η : 𝕋 => ⟪(η : 𝔽), R i⟫ ^ 2) σ :=
    integrable_sphere_of_continuous 5 _
      ((continuous_subtype_val.inner (𝕜 := ℝ) continuous_const).pow 2)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num :
    (0 : ℝ) ≤ 6), integral_const_mul]
  simp_rw [EuclideanSpace.real_norm_sq_eq (Matrix.toEuclideanLin P _), ← hR]
  rw [integral_finsetSum _ fun i _ => hi i, mul_sum, hP]
  refine sum_congr rfl fun i _ => ?_
  rw [show (fun η : 𝕋 => ⟪(η : 𝔽), R i⟫ ^ 2) =
    (fun η : 𝕋 => ⟪(η : 𝔽), R i⟫ * ⟪(η : 𝔽), R i⟫) from funext fun _ => sq _,
    sphere_inner_moment, real_inner_self_eq_norm_sq]
  push_cast
  ring

end HarmonicMap
