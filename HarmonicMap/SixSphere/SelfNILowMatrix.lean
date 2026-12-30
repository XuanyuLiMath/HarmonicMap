module

public import HarmonicMap.Defs.SelfNHProfiles
public import HarmonicMap.Defs.SelfMS
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix coefficients of the low radial average

III.7B.5 of `main.tex`, (7B.5). Symmetry combines the two mixed
pairings. Skew symmetry reverses one of them and eliminates the two
diagonal pairings.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ni_low_symmetric (b v : 𝔽) (t r : ℝ) (hr : r ^ 2 = 1 - t ^ 2)
    (T : 𝕄) (hs : Tᵀ = T) :
    selfLAZeroHigh b v (selfLCMean b v t) ((21 / 4 * t * (1 - t ^ 2)) • b) t 0 T 0 =
      (selfNHRBB r * ⟪b, toEuclideanLin T b⟫ + selfNHRBV r * ⟪b, toEuclideanLin T v⟫ +
        selfNHRVV r * ⟪v, toEuclideanLin T v⟫) / Real.sqrt 6 := by
  have he : ⟪v, toEuclideanLin T b⟫ = ⟪b, toEuclideanLin T v⟫ := by
    rw [real_inner_comm (toEuclideanLin T b) v, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial, hs]
  have h (U M G F : 𝔽) : selfLAZeroRow U M G F 0 T 0 =
      ⟪U - G, toEuclideanLin T F⟫ / Real.sqrt 6 := by simp [selfLAZeroRow]
  rw [selfLAZeroHigh, h, h, ← mul_div_assoc, ← add_div]
  apply congrArg (· / Real.sqrt 6)
  simp only [selfLAU, selfLAGDual, selfPairDOne, selfPairP, selfPairD, selfLCMean,
    map_add, map_smul, inner_add_left, inner_sub_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_zero_left, he]
  unfold selfLAUB selfLAUV selfNHRBB selfNHRBV selfNHRVV
  rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, show r ^ 6 = (r ^ 2) ^ 3 by ring,
    show r ^ 4 = (r ^ 2) ^ 2 by ring, hr]
  ring

private theorem ni_low_skew (b v : 𝔽) (t : ℝ) (ht : 0 ≤ 1 - t ^ 2)
    (N : 𝕄) (hn : Nᵀ = -N) :
    selfLAZeroHigh b v (selfLCMean b v t) ((21 / 4 * t * (1 - t ^ 2)) • b) t 0 0 N =
      selfNHNBV (Real.sqrt (1 - t ^ 2)) * ⟪b, toEuclideanLin N v⟫ / Real.sqrt 6 := by
  have he (x y : 𝔽) : ⟪x, toEuclideanLin N y⟫ = -⟪y, toEuclideanLin N x⟫ := by
    rw [real_inner_comm (toEuclideanLin N y) x, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      hn, map_neg, LinearMap.neg_apply, inner_neg_right]
  have hz (x : 𝔽) : ⟪x, toEuclideanLin N x⟫ = 0 := by linarith only [he x x]
  have h (U M G F : 𝔽) : selfLAZeroRow U M G F 0 0 N =
      ⟪-U + (2 : ℝ) • M - G, toEuclideanLin N F⟫ / Real.sqrt 6 := by simp [selfLAZeroRow]
  rw [selfLAZeroHigh, h, h, ← mul_div_assoc, ← add_div]
  apply congrArg (· / Real.sqrt 6)
  simp only [selfLAU, selfLAM, selfLAGDual, selfPairDOne, selfPairP, selfPairD, selfLCMean,
    map_add, map_smul, inner_add_left, inner_sub_left, inner_neg_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_zero_left, hz, he v b]
  unfold selfLAUB selfLAUV selfOCFiveMB selfOCFiveMV selfNHNBV
  let r := Real.sqrt (1 - t ^ 2)
  rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, show r ^ 6 = (r ^ 2) ^ 3 by ring,
    show r ^ 5 = (r ^ 2) ^ 2 * r by ring, show r ^ 4 = (r ^ 2) ^ 2 by ring,
    show r ^ 3 = r ^ 2 * r by ring, Real.sq_sqrt ht]
  unfold r
  ring

/-- The symmetric and skew rows of (7B.5), including the derivative of the low mean. -/
theorem self_ni_low_matrix (b v : 𝔽) (t : ℝ) (ht : 0 ≤ 1 - t ^ 2)
    (T N : 𝕄) (hs : Tᵀ = T) (hn : Nᵀ = -N) :
    let r := Real.sqrt (1 - t ^ 2)
    let F := selfMSLow b v (selfLCMean b v t) ((21 / 4 * t * (1 - t ^ 2)) • b) t
    F (0, T, 0) = (selfNHRBB r * ⟪b, toEuclideanLin T b⟫ +
      selfNHRBV r * ⟪b, toEuclideanLin T v⟫ + selfNHRVV r * ⟪v, toEuclideanLin T v⟫) /
        Real.sqrt 6 ∧
    F (0, 0, N) = selfNHNBV r * ⟪b, toEuclideanLin N v⟫ / Real.sqrt 6 := by
  intro r F
  simp only [F, selfMSLow, mul_zero]
  exact ⟨ni_low_symmetric b v t r (Real.sq_sqrt ht) T hs, ni_low_skew b v t ht N hn⟩

end HarmonicMap
