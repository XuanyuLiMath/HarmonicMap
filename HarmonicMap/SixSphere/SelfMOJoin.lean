module

public import HarmonicMap.Defs.SelfMO
public import HarmonicMap.SixSphere.SelfAKFrame
import HarmonicMap.SixSphere.SelfAKEvenExpand
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reconstructing the first angular coefficient

III.6B.4 of `main.tex`, (FL3). The trace, symmetric trace-free and skew
coordinates are orthogonal. The diagonal cubic source pairs only with
the first two coordinates.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem mo_skew_pair (T N : 𝕄) (ht : Tᵀ = T) (hn : Nᵀ = -N) :
    (T * Nᵀ).trace = 0 := by
  rw [hn, Matrix.mul_neg, trace_neg, trace_mul_comm, self_ak_skew_trace T N ht hn, neg_zero]

/-- Squared mass in the three normalized angular coordinates. -/
theorem self_mo_join (h : ℝ) (S N : 𝕄) (hS : Sᵀ = S) (hz : S.trace = 0) (hN : Nᵀ = -N) :
    ‖selfMOJoin h S N‖ ^ 2 = h ^ 2 + ‖S‖ ^ 2 + ‖N‖ ^ 2 := by
  let T := (h / Real.sqrt 6) • (1 : 𝕄)
  have ht : (T + S)ᵀ = T + S := by
    unfold T
    rw [transpose_add, transpose_smul, transpose_one, hS]
  have hp : (T * Sᵀ).trace = 0 := by
    unfold T
    rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_transpose, hz, smul_zero]
  have hm : ‖T‖ ^ 2 = h ^ 2 := by
    unfold T
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num),
      ← self_ak_trace, transpose_one, Matrix.one_mul, trace_one, Fintype.card_fin]
    push_cast
    ring
  change ‖T + S + N‖ ^ 2 = _
  rw [self_ak_restore, mo_skew_pair (T + S) N ht hN, self_ak_restore, hp, hm]
  ring

/-- Only the trace and symmetric part contribute to a diagonal pairing. -/
theorem self_mo_pair (h : ℝ) (S N : 𝕄) (d : Fin 6 → ℝ) (hN : Nᵀ = -N) :
    (diagonal d * (selfMOJoin h S N)ᵀ).trace =
      ((∑ i, d i) / Real.sqrt 6) * h + (diagonal d * Sᵀ).trace := by
  rw [selfMOJoin, transpose_add, Matrix.mul_add, trace_add,
    mo_skew_pair (diagonal d) N (diagonal_transpose d) hN, add_zero,
    transpose_add, transpose_smul, transpose_one, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, trace_add, trace_smul, trace_diagonal, smul_eq_mul]
  ring

/-- The centered and uncentered first-mode matrices in the same frame. -/
theorem self_mo_frame (O : 𝕄) (α : Fin 7 → ℝ) :
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let D := diagonal (fun i : Fin 6 => Real.sqrt 6 / (7 * M₀) * α i.castSucc)
    let A := (Real.sqrt 6)⁻¹ • (O + 1)
    let h := h₀ - selfAKTrace O
    let S := selfAKSym O - S₀
    let N := selfAKSkew O
    A - D = selfMOJoin h S N ∧ A = selfMOJoin (h + (1 - h₀)) (S + S₀) (N + 0) := by
  intro M₀ m S₀ h₀ D A h S N
  have h₆ : Real.sqrt 6 ≠ 0 := by positivity
  have hc : (1 - h₀) / Real.sqrt 6 = Real.sqrt 6 / (7 * M₀) * m := by
    have hM : M₀ ≠ 0 := by unfold M₀; positivity
    unfold h₀ m
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    ring
  have hD : D = ((1 - h₀) / Real.sqrt 6) • (1 : 𝕄) + S₀ := by
    rw [hc]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [D, S₀, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        diagonal_apply_eq, smul_eq_mul]
      ring
    · simp [D, S₀, hij]
  have hO := congrArg (fun P : 𝕄 => (Real.sqrt 6)⁻¹ • P) (self_ak_frame O).2.2.2.1
  simp only [smul_smul, inv_mul_cancel₀ h₆, one_smul] at hO
  have hA : A = selfMOJoin (h + (1 - h₀)) (S + S₀) (N + 0) := by
    unfold A selfMOJoin S N
    rw [smul_add, hO, show h + (1 - h₀) = 1 - selfAKTrace O by unfold h; ring,
      sub_div, one_div, sub_smul]
    abel
  refine ⟨?_, hA⟩
  rw [hA, hD]
  unfold selfMOJoin
  rw [add_div, add_smul]
  abel

end HarmonicMap
