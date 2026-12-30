module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The zonal correction for a trace-free tensor

III.1.27, `main.tex` lines 10303–10331. Apply the scalar diagonal
estimate in an orthonormal basis of the span of the seven entries.
Symmetry gives the average of the two axis weights on each remaining
pair of entries.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem g_nineteen_diagonal {x : Fin 7 → ℝ} {τ : ℝ}
    (hd : ∀ c : Fin 7 → ℝ, (∑ i, c i) = 0 →
      τ * (∑ i, c i ^ 2) - 0.105 * (7 / 6 * c (Fin.last 6) ^ 2) ≤ ∑ i, x i * c i ^ 2)
    (D : Fin 7 → E) (hD : ∑ i, D i = 0) :
    (∑ i, (τ - x i) * ‖D i‖ ^ 2) ≤ 0.105 * (7 / 6 * ‖D (Fin.last 6)‖ ^ 2) := by
  let V := Submodule.span ℝ (Set.range D)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range D)
  let d : Fin 7 → V := fun i => ⟨D i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hd₀ : ∑ i, d i = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hD
  let e := stdOrthonormalBasis ℝ V
  have ha (a : Fin (Module.finrank ℝ V)) :
      (∑ i, (τ - x i) * ⟪e a, d i⟫ ^ 2) ≤ 0.105 * (7 / 6 * ⟪e a, d (Fin.last 6)⟫ ^ 2) := by
    have h := hd (fun i => ⟪e a, d i⟫) (by rw [← inner_sum, hd₀, inner_zero_right])
    simp only [sub_mul, sum_sub_distrib, ← Finset.mul_sum]
    exact sub_le_comm.mp h
  have h := sum_le_sum (s := univ) fun a _ => ha a
  rw [sum_comm] at h
  simp only [← Finset.mul_sum, e.sum_sq_inner_right] at h
  exact h

/-- The trace-free estimate with a correction for the last diagonal entry. -/
theorem self_g_nineteen_trace {x : Fin 7 → ℝ} (hx : Antitone x)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10)
    (hd : ∀ c : Fin 7 → ℝ, (∑ i, c i) = 0 →
      (0.247 + 0.70 * x (Fin.last 6)) * (∑ i, c i ^ 2) -
        0.105 * (7 / 6 * c (Fin.last 6) ^ 2) ≤ ∑ i, x i * c i ^ 2)
    (C : Fin 7 → Fin 7 → E) (hsymm : ∀ i j, C i j = C j i) (htr : ∑ i, C i i = 0) :
    (0.247 + 0.70 * x (Fin.last 6)) * (∑ i, ∑ j, ‖C i j‖ ^ 2) -
      0.105 * (7 / 6 * ‖C (Fin.last 6) (Fin.last 6)‖ ^ 2) ≤
        ∑ i, x i * ∑ j, ‖C i j‖ ^ 2 := by
  let τ := 0.247 + 0.70 * x (Fin.last 6)
  let A := fun i j => (τ - x i) * ‖C i j‖ ^ 2
  have hfirst (i : Fin 7) (hi : i ≠ Fin.last 6) : 0.563 ≤ x i :=
    h₆.trans (hx (show i ≤ (5 : Fin 7) from Nat.le_of_lt_succ ((Fin.le_last i).lt_of_ne hi)))
  have hpair (i j : Fin 7) (hij : j ≠ i) : A i j + A j i ≤ 0 := by
    have h : τ - x i + (τ - x j) ≤ 0 := by
      unfold τ
      by_cases hi : i = Fin.last 6
      · have hj : j ≠ Fin.last 6 := fun h => hij (h.trans hi.symm)
        linarith only [hfirst j hj, hx (Fin.le_last i), hl]
      · linarith only [hfirst i hi, hx (Fin.le_last j), hl]
    unfold A
    rw [hsymm j i, ← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
  have hrow (i : Fin 7) : ∑ j, (A i j + A j i) ≤ A i i + A i i := by
    rw [← sum_erase_add univ _ (mem_univ i)]
    exact add_le_of_nonpos_left (sum_nonpos fun j hj => hpair i j (mem_erase.mp hj).1)
  have hsum : (∑ i, ∑ j, A i j) ≤ ∑ i, A i i := by
    have h := sum_le_sum (s := univ) fun i _ => hrow i
    simp only [sum_add_distrib] at h
    rw [show (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j from sum_comm] at h
    linarith only [h]
  have h := hsum.trans (g_nineteen_diagonal hd (fun i => C i i) htr)
  apply sub_le_comm.mpr
  simpa only [A, τ, sub_mul, sum_sub_distrib, ← Finset.mul_sum] using h

end HarmonicMap
