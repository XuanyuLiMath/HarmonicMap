module

public import HarmonicMap.SixSphere.SelfAKPair
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The diagonal strong mean in the coordinates of (FI3)

III.7D.3 of `main.tex`. Compare the two normalizations
of the strong amplitudes. A diagonal matrix has no hidden
off-diagonal contribution to its squared norm.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Read the six individual centered entries in the strong frame. -/
theorem self_oa_mean {s : ℝ} {x α : Fin 7 → ℝ}
    (hα : ∀ i, α i = Real.sqrt s * Real.sqrt (x i)) :
    let M := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S := (Real.sqrt 6 / (7 * M)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let a := fun i : Fin 6 => Real.sqrt (x i.castSucc)
    let c := 6 / (7 * M * Real.sqrt 6)
    ∀ i, S i i = c * Real.sqrt s * (a i - (∑ j, a j) / 6) := by
  intro M m S a c i
  have he : Real.sqrt 6 / (7 * M) = c := by
    unfold c
    have hm : 0 < M := by unfold M; positivity
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [← mul_assoc, mul_right_comm, ← sq, Real.sq_sqrt (by norm_num)]
  simp only [S, m, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, hα, ← Finset.mul_sum, he, a]
  ring

/-- The squared Frobenius norm in diagonal coordinates. -/
theorem self_oa_diag (S : 𝕄) (hd : ∀ i j, i ≠ j → S i j = 0) :
    (∑ i, S i i ^ 2) = ‖S‖ ^ 2 := by
  rw [self_ak_frobenius]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    rw [hd i j (Ne.symm hj), zero_pow (by decide : 2 ≠ 0)]
  · simp

end HarmonicMap
