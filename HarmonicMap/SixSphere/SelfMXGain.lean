module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The signed gain from the constant lowering row

III.7B.3 of `main.tex`, (FR26). Retain the mixed inner product when
bounding the squared norm by the two endpoints of each diagonal entry.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem mx_gain_scalar (X Y a d s e : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hs : 0 ≤ s) (he : |e| ≤ s) :
    (X - e * Y) ^ 2 ≤ (X + s * Y) ^ 2 + s * (d * X - a * Y) ^ 2 / (a * d) := by
  have h₁ : 0 ≤ s + e := by linarith only [(abs_le.mp he).1]
  have h₂ : 0 ≤ s - e := sub_nonneg.mpr (abs_le.mp he).2
  have h₃ : 0 ≤ s ^ 2 - e ^ 2 := sub_nonneg.mpr
    (sq_le_sq.mpr (by rw [abs_of_nonneg hs]; exact he))
  rw [add_comm ((X + s * Y) ^ 2), ← sub_le_iff_le_add, le_div_iff₀ (mul_pos ha hd)]
  linarith only [mul_nonneg h₁ (sq_nonneg (d * X + a * Y)),
    mul_nonneg h₂ (sq_nonneg (d * X - a * Y)),
    mul_nonneg (mul_nonneg (mul_pos ha hd).le h₃) (sq_nonneg Y)]

/-- The signed refinement of the squared numerator in the (Y,0) row. -/
theorem self_mx_gain (b v : EuclideanSpace ℝ (Fin 6)) (e : Fin 6 → ℝ) (a c d f s : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hs : 0 ≤ s) (he : ∀ i, |e i| ≤ s) :
    let A := a + s * d
    let C := c + s * f
    (∑ i, ((a - d * e i) * b i - (c - f * e i) * v i) ^ 2) ≤
      (A * ‖b‖ + C * ‖v‖) ^ 2 - 2 * A * C * (‖b‖ * ‖v‖ + ⟪b, v⟫) +
        s * (a * f - c * d) ^ 2 / (a * d) * ‖v‖ ^ 2 := by
  intro A C
  have hi (i : Fin 6) :
      ((a - d * e i) * b i - (c - f * e i) * v i) ^ 2 ≤
        A ^ 2 * b i ^ 2 + C ^ 2 * v i ^ 2 - 2 * A * C * (v i * b i) +
          s * (a * f - c * d) ^ 2 / (a * d) * v i ^ 2 := by
    have h := mx_gain_scalar (a * b i - c * v i) (d * b i - f * v i) a d s (e i)
      ha hd hs (he i)
    rw [show (a - d * e i) * b i - (c - f * e i) * v i =
      (a * b i - c * v i) - e i * (d * b i - f * v i) by ring]
    refine h.trans_eq ?_
    unfold A C
    ring
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply b v, RCLike.inner_apply, conj_trivial]
  ring

end HarmonicMap
