module

public import HarmonicMap.SixSphere.SelfMultiplierProjection
public import HarmonicMap.SixSphere.SelfMultiplierOperator
import HarmonicMap.SixSphere.SelfAxesIsometry
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic multiplication on the first angular mode

III.2C.2, (2C.3), `main.tex` lines 11286–11310. The linear projection
and the ladder identity determine both parts of the product. The
operator bound on the symmetric trace-free multiplier then gives the
improved squared bound 1.35 on the degree-three part.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Squared masses for the product with the normalized linear coordinate,
including the sharp upward bound in the first row of (2C.3). -/
theorem self_multiplier_linear (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    (hn : ‖T‖ ^ 2 = 24) (a : 𝔽) :
    let φ := harmonicProj 5 2 (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫)
    6 * ‖dirStep 5 1 a φ‖ ^ 2 = ‖Matrix.toEuclideanLin T a‖ ^ 2 / 16 ∧
      6 * ‖sphereMul 5 a φ‖ ^ 2 =
        0.6 * ‖a‖ ^ 2 + 0.1 * ‖Matrix.toEuclideanLin T a‖ ^ 2 ∧
      6 * ‖dirStep 5 3 a φ‖ ^ 2 ≤ 1.35 * ‖a‖ ^ 2 := by
  intro φ
  obtain ⟨hq, hd⟩ := self_multiplier_projection T hs ht
  have hφ : φ ∈ sphericalHarmonic 5 2 := harmonicProj_mem 5 2 _
  have hunit : ‖φ‖ ^ 2 = 1 := by
    have hm := (self_axes_isometry T hs ht).1
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24),
      integral_const_mul, hn] at hm
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hq hq]
    simp only [← sq]
    linarith only [hm]
  have hlow : 6 * ‖dirStep 5 1 a φ‖ ^ 2 = ‖Matrix.toEuclideanLin T a‖ ^ 2 / 16 := by
    have hT : T.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
    have hL := isSymmetric_toEuclideanLin_iff.mpr hT
    have he : ⇑(dirStep 5 1 a φ) =ᵐ[σ] fun η =>
        ⟪(η : 𝔽), Matrix.toEuclideanLin T a⟫ / 4 := by
      filter_upwards [hd a] with η h
      rw [h, ← hL a (η : 𝔽), real_inner_comm]
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
    simp only [div_mul_div_comm, integral_div, sphere_inner_moment,
      real_inner_self_eq_norm_sq, Nat.cast_ofNat]
    ring
  have hstep := (sphereMul_eq_dirStep_add (l := 1) a hφ).2
  norm_num only [Nat.cast_one, Nat.cast_ofNat, hunit, mul_one] at hstep
  have hsum := inner_sphereMul_dirStep (l := 1) a a hφ hφ
  simp only [real_inner_self_eq_norm_sq] at hsum
  refine ⟨hlow, ?_, ?_⟩
  · linarith only [hlow, hstep, hsum]
  · linarith only [hlow, hstep, self_multiplier_operator T hs ht hn a]

end HarmonicMap
