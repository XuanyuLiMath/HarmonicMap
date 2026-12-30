module

public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfOCFiveMode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace, symmetric and skew rows of the first interaction

III.5E.2 of `main.tex`. Apply the angular moment identities to
the two placements of the linear field. The skew term changes sign
when the matrix is transposed.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Scalar components of a moment matrix and its transpose in one direction. -/
theorem self_oc_five_frame (a F : 𝔽) (O : 𝕄) :
    let S := ⟪a, Matrix.toEuclideanLin (selfAKSym O) F⟫
    let N := ⟪a, Matrix.toEuclideanLin (selfAKSkew O) F⟫
    let H := selfAKTrace O
    ⟪a, Matrix.toEuclideanLin O F⟫ = Real.sqrt 6 * (S + N) - H * ⟪a, F⟫ ∧
      ⟪a, Matrix.toEuclideanLin Oᵀ F⟫ = Real.sqrt 6 * (S - N) - H * ⟪a, F⟫ ∧
        O.trace = -6 * H := by
  intro S N H
  obtain ⟨hs, -, hn, ho, -⟩ := self_ak_frame O
  have h₆ : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  rw [smul_sub, smul_smul, mul_div_cancel₀ _ h₆] at ho
  have hid : Matrix.toEuclideanLin (1 : 𝕄) = LinearMap.id := Matrix.toLpLin_one 2
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [ho]
    rw [map_sub, map_smul, map_add, map_smul, hid, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, inner_add_right]
  · conv_lhs =>
      rw [ho, transpose_sub, transpose_smul, transpose_add, hs, hn, ← sub_eq_add_neg,
        transpose_smul, transpose_one]
    rw [map_sub, map_smul, map_sub, map_smul, hid, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, inner_sub_right]
  · unfold H selfAKTrace
    ring

end HarmonicMap
