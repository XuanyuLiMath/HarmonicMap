module

public import HarmonicMap.Defs.SelfMO
import HarmonicMap.SixSphere.SelfOAMean
import Mathlib.Tactic.Ring

/-!
# The centered cubic in the strong frame

III.7D.3–4 of `main.tex`. Use the diagonal coordinates for the cubic
in (FI24) and the normalized squared length of the mean in (FI26).
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

/-- Centering the diagonal removes the trace and gives the sum of squared deviations. -/
theorem self_of_cubic (d : Fin 6 → ℝ) :
    let C := selfMOCubic d
    Cᵀ = C ∧ C.trace = 0 ∧ (∀ i j, i ≠ j → C i j = 0) ∧
      ‖C‖ ^ 2 = ∑ i, (d i - (∑ j, d j) / 6) ^ 2 := by
  intro C
  have hd (i j : Fin 6) (hij : i ≠ j) : C i j = 0 := by
    simp [C, selfMOCubic, hij]
  refine ⟨?_, ?_, hd, ?_⟩
  · unfold C selfMOCubic
    rw [transpose_sub, diagonal_transpose, transpose_smul, transpose_one]
  · unfold C selfMOCubic
    rw [trace_sub, trace_diagonal, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  · rw [← self_oa_diag C hd]
    simp only [C, selfMOCubic, Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq, mul_one]

/-- Recover the squared matrix norm from the strong spread parameter. -/
theorem self_of_scale (S : Matrix (Fin 6) (Fin 6) ℝ) :
    let p := 52 * ‖S‖ / 6.85
    ‖S‖ ^ 2 = (6.85 / 52) ^ 2 * p ^ 2 := by
  dsimp only
  ring

end HarmonicMap
