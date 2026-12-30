module

public import HarmonicMap.Defs.SelfLF
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Action of a column on the high mean

III.6B.1, (EV1) of `main.tex`. Moving a matrix across the inner
product reverses the sign of the skew term, both for the coefficient
and for its weighted derivative.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lf_transpose (S N : 𝕄) (a F : 𝔽) (hs : Sᵀ = S) (hn : Nᵀ = -N) :
    ⟪toEuclideanLin S a, F⟫ = ⟪a, toEuclideanLin S F⟫ ∧
    ⟪toEuclideanLin N a, F⟫ = -⟪a, toEuclideanLin N F⟫ := by
  constructor
  · rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, hs]
  · rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial, hn, map_neg, LinearMap.neg_apply,
      inner_neg_left, neg_neg]

private theorem lf_row_scalars (U M G D t h h' z s n s' n' : ℝ) :
    ((U + 6 * M + 5 * G) / 6 * h + t * (-5 * D / 3) * h') * z +
      Real.sqrt (6 / 5) * (Real.sqrt 5 / 6 * (U - G) * s + t * (Real.sqrt 5 / 3 * D) * s') -
      Real.sqrt 2 * ((-U + 2 * M - G) / Real.sqrt 12 * -n + t * (D / Real.sqrt 3) * -n') =
    h / 6 * (U * z + 6 * (M * z) + 5 * (G * z)) +
      ((U * s - G * s) + (-(U * n) + 2 * (M * n) - G * n)) / Real.sqrt 6 -
      2 * t * (h' / 6 * (5 * (D * z)) + (-(D * s') + -(D * n')) / Real.sqrt 6) := by
  have hr : Real.sqrt (6 / 5) * Real.sqrt 5 = 6 / Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (by norm_num),
      eq_div_iff (by positivity), Real.mul_self_sqrt (by norm_num)]
  have hn : Real.sqrt 2 / Real.sqrt 12 = 1 / Real.sqrt 6 := by
    rw [← Real.sqrt_div (by positivity), Real.sqrt_eq_iff_eq_sq (by positivity),
      div_pow, Real.sq_sqrt (by norm_num)]
    · norm_num
    · positivity
  have hn' : Real.sqrt 2 / Real.sqrt 3 = 2 / Real.sqrt 6 := by
    rw [← Real.sqrt_div (by positivity), Real.sqrt_eq_iff_eq_sq (by positivity),
      div_pow, Real.sq_sqrt (by norm_num)]
    · norm_num
    · positivity
  linear_combination ((U - G) * s / 6 + t * D * s' / 3) * hr +
    ((-U + 2 * M - G) * n) * hn + (t * D * n') * hn'

/-- Pairing a column with the mean recovers the two signed degree-zero rows. -/
theorem self_lf_row (B V t h : ℝ) (S N : 𝕄) (h' : ℝ) (S' N' : 𝕄) (a F : 𝔽)
    (hs : Sᵀ = S) (hn : Nᵀ = -N) (hs' : S'ᵀ = S') (hn' : N'ᵀ = -N') :
    ⟪selfLFColumn B V t h S N h' S' N' a, F⟫ =
      selfLAZeroRow (selfLFU B V t • a) (selfLFM B V t • a) (selfLFG B V t • a) F h S N -
        2 * t * selfLAZeroRow 0 0 (selfLFD B V t • a) F h' S' N' := by
  obtain ⟨hS, hN⟩ := lf_transpose S N a F hs hn
  obtain ⟨hS', hN'⟩ := lf_transpose S' N' a F hs' hn'
  simp only [selfLFColumn, selfLEAct, selfLFTrace, selfLFSym, selfLFSkew, selfLAZeroRow,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_zero, neg_zero,
    zero_add, zero_sub, inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
    hS, hN, hS', hN']
  exact lf_row_scalars _ _ _ _ _ _ _ _ _ _ _ _

end HarmonicMap
