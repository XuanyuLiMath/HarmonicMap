module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace identity for the cubic coefficient

III.3D.1, `main.tex` lines 12894–12946. Expand the diagonal
coefficient before summing the six axes. Keeping the common
factor outside avoids dividing by the linear mass at zero.
-/

open Finset

public section

namespace HarmonicMap

/-- The pointwise cubic coefficient used for both parts of (FI3). -/
theorem self_fi_trace_point (a δ : Fin 6 → ℝ) {v s : ℝ} (hs : 0 ≤ s) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let Di := fun i => 15.36 - 12.9 * v + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let C := fun i => 2 * Real.sqrt (16 * s / 6237) * (99 / 128 * Di i * a i - b i)
    ∀ i, C i = 8 / Real.sqrt 6237 * Real.sqrt s *
      ((0.38 - 99 / 128 * 12.9 * v) * a i - 12 * (S / 6) * δ i -
        (4.5 - 99 / 128 * (38 / 13)) * (a i * δ i) - 2.660625 * (a i * δ i ^ 2) + 2 * T) := by
  intro S T b Di C i
  have h₁₆ : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold C Di b
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h₁₆]
  ring

/-- The trace coordinate of the cubic matrix after using the centered deviations. -/
theorem self_fi_trace_identity (a δ : Fin 6 → ℝ) {v s : ℝ}
    (hδ : ∑ i, δ i = 0) (hs : 0 ≤ s) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let Di := fun i => 15.36 - 12.9 * v + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let C := fun i => 2 * Real.sqrt (16 * s / 6237) * (99 / 128 * Di i * a i - b i)
    (∑ i, C i) / Real.sqrt 6 =
      Real.sqrt s * (8 / Real.sqrt 6237 * Real.sqrt 6 *
        ((0.38 - 99 / 128 * 12.9 * v) * (S / 6) +
          (2 - (4.5 - 99 / 128 * (38 / 13)) / 6) * T -
          2.660625 / 6 * (∑ i, a i * δ i ^ 2))) := by
  intro S T b Di C
  have h₆ (t : ℝ) : t / Real.sqrt 6 = t * Real.sqrt 6 / 6 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
  rw [h₆, sum_congr rfl fun i _ => self_fi_trace_point a δ (v := v) hs i]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hδ, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold S T
  ring

end HarmonicMap
