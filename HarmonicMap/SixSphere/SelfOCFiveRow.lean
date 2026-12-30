module

public import HarmonicMap.SixSphere.SelfOCFiveFrame
public import HarmonicMap.Defs.SelfOCFive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One direction of the odd first interaction

III.5E.2 of `main.tex`. The combination of the original
radial derivative and the extra multiple of d in the undifferentiated
term gives the operator K after multiplication by height.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The three signed rows of (OC5) for one direction before centering. -/
theorem self_oc_five_row (a F : 𝔽) (O E : 𝕄) (t u m G d : ℝ) :
    let H := G + 2 * (1 - t ^ 2) * d
    ((u - m) * ⟪a, Matrix.toEuclideanLin Oᵀ F⟫ + (m - H) * ⟪a, Matrix.toEuclideanLin O F⟫ +
      O.trace * ((m + H) * ⟪a, F⟫)) / 6 -
      2 * t * ((-d * ⟪a, Matrix.toEuclideanLin E F⟫ + E.trace * (d * ⟪a, F⟫)) / 6) =
        selfOCFiveForm a F (selfOCFiveS t u G d O E)
          (selfOCFiveN t u m G d O E) (selfOCFiveH t u m G d O E) := by
  intro H
  obtain ⟨ho, ho', htr⟩ := self_oc_five_frame a F O
  obtain ⟨he, -, hte⟩ := self_oc_five_frame a F E
  rw [ho, ho', htr, he, hte]
  unfold selfOCFiveForm selfOCFiveH selfOCFiveS selfOCFiveN H
  simp only [map_smul, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, real_inner_smul_right, inner_add_right, inner_sub_right]
  ring

/-- The two matrix-valued numerators still have the required symmetries. -/
theorem self_oc_five_rows (O E : 𝕄) (t u m G d : ℝ) :
    let S := selfOCFiveS t u G d O E
    let N := selfOCFiveN t u m G d O E
    Sᵀ = S ∧ S.trace = 0 ∧ Nᵀ = -N := by
  intro S N
  obtain ⟨hs, ht, hn, -, -⟩ := self_ak_frame O
  obtain ⟨hs', ht', hn', -, -⟩ := self_ak_frame E
  unfold S N selfOCFiveS selfOCFiveN
  refine ⟨?_, ?_, ?_⟩
  · simp only [transpose_add, transpose_sub, transpose_smul, hs, hs']
  · simp only [trace_add, trace_smul, trace_sub, ht, ht', smul_zero, sub_zero, add_zero]
  · simp only [transpose_add, transpose_sub, transpose_smul, hn, hn', smul_neg]
    rw [neg_sub_neg, neg_add, ← smul_neg (2 * d), neg_sub]

end HarmonicMap
