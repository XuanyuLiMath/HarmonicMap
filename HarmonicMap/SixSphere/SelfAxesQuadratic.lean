module

public import HarmonicMap.Defs.CurrentOperator
public import Mathlib.LinearAlgebra.Matrix.Trace
public import HarmonicMap.Sphere.DirStep

/-!
# Harmonic quadratics for the six axes

Matrix form used in III.2B.3 (AX5) and III.2C.2 of `main.tex`.
-/

open MeasureTheory Metric MvPolynomial
open scoped RealInnerProductSpace Matrix

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- A harmonic quadratic with its gradient in matrix coordinates. -/
theorem self_axes_quadratic (T : Matrix (Fin 6) (Fin 6) ℝ) (hs : Tᵀ = T)
    (ht : T.trace = 0) :
    ∃ P : MvPolynomial (Fin 6) ℝ, P.IsHomogeneous 2 ∧
      (∑ i, pderiv i (pderiv i P)) = 0 ∧
      (∀ w : 𝔽, eval (fun i => w i) P = ⟪w, Matrix.toEuclideanLin T w⟫) ∧
      ∀ (i : Fin 6) (w : 𝔽), eval (fun j => w j) (pderiv i P) =
        2 * Matrix.toEuclideanLin T w i := by
  let R := fun i : Fin 6 => ∑ j, C (T i j) * X j
  let P := ∑ i, R i * X i
  have hR (i k : Fin 6) : pderiv k (R i) = C (T i k) := by
    unfold R
    rw [map_sum, Finset.sum_eq_single k, pderiv_C_mul, pderiv_X_self, mul_one]
    · intro j _ hj
      rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
    · exact fun h => absurd (Finset.mem_univ k) h
  have hP (k : Fin 6) : pderiv k P = R k + R k := by
    unfold P
    rw [map_sum]
    simp only [pderiv_mul, hR, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by
        rw [show T i k = T k i from congrArg (fun M => M k i) hs]
    · rw [Finset.sum_eq_single k, pderiv_X_self, mul_one]
      · intro j _ hj
        rw [pderiv_X_of_ne hj, mul_zero]
      · exact fun h => absurd (Finset.mem_univ k) h
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · have hr (i) : (R i).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (T i j) j
    exact IsHomogeneous.sum _ _ _ fun i _ => (hr i).mul (isHomogeneous_X (R := ℝ) i)
  · have h : ∑ i, T i i = 0 := ht
    simp only [hP, map_add, hR, Finset.sum_add_distrib, ← map_sum, h, map_zero, add_zero]
  · intro w
    simp only [P, R, eval_sum, eval_mul, eval_C, eval_X, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    rfl
  · intro i w
    rw [hP, map_add, ← two_mul]
    simp only [R, eval_sum, eval_mul, eval_C, eval_X]
    rfl

end HarmonicMap
