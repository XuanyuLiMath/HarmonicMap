module

public import HarmonicMap.Defs.SelfBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two exceptional transverse blocks

III.5D.2 and III.5G.2 of `main.tex`. Weight the entries of each row separately
and collect the resulting costs by input column.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem oc_two (u v : E) : ‖u + v‖ ^ 2 ≤ 11 * ‖u‖ ^ 2 + 1.1 * ‖v‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  linarith only [h, sq_nonneg (10 * ‖u‖ - ‖v‖)]

omit [NormedSpace ℝ E] in
private theorem oc_three (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 6 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (u + v) w).trans
    (add_le_add_left (norm_add_le u v) ‖w‖)) 2
  linarith only [h, sq_nonneg (‖u‖ - 3 * ‖v‖), sq_nonneg (2 * ‖u‖ - 3 * ‖w‖),
    sq_nonneg (2 * ‖v‖ - ‖w‖)]

private theorem oc_cost {a b c d e f k l t : ℝ} (x : Fin 3 → E)
    (hk : 0 ≤ k) (hl : k = l * t) :
    ‖a • x 0‖ ^ 2 + ‖b • x 0 + c • x 1‖ ^ 2 +
      k * ‖d • x 0 + e • x 1 + f • x 2‖ ^ 2 ≤
      (a ^ 2 + 11 * b ^ 2 + 2 * (k * d ^ 2)) * ‖x 0‖ ^ 2 +
      (1.1 * c ^ 2 + 6 * (k * e ^ 2)) * ‖x 1‖ ^ 2 + 3 * (l * f ^ 2) * (t * ‖x 2‖ ^ 2) := by
  refine (add_le_add (add_le_add le_rfl (oc_two _ _))
    (mul_le_mul_of_nonneg_left (oc_three _ _ _) hk)).trans_eq ?_
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hl]
  ring

/-- The column maximum in the second line of (5D.3), with either radial scaling. -/
theorem self_oc_one (even : Bool) (a b d c e f : ℝ) (x : Fin 3 → E) :
    let δ : ℝ := if even then 0.5 else 0
    let k : ℝ := if even then 2 / 3 else 1
    let l : ℝ := if even then 4 / 3 else 1
    let A := a ^ 2 + 11 * b ^ 2 + 2 * (k * d ^ 2)
    let B := 1.1 * c ^ 2 + 6 * (k * e ^ 2)
    let C := 3 * (l * f ^ 2)
    ‖a • x 0‖ ^ 2 + ‖b • x 0 + c • x 1‖ ^ 2 +
      k * ‖d • x 0 + e • x 1 + f • x 2‖ ^ 2 ≤
      max A (max B C) * (selfBlockMass x - δ * ‖x 2‖ ^ 2) := by
  intro δ k l A B C
  have hk : 0 ≤ k := by cases even <;> norm_num [k]
  have hl : k = l * (1 - δ) := by cases even <;> norm_num [k, l, δ]
  have ht : 0 ≤ 1 - δ := by cases even <;> norm_num [δ]
  have hm : selfBlockMass x - δ * ‖x 2‖ ^ 2 =
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + (1 - δ) * ‖x 2‖ ^ 2 := by unfold selfBlockMass; ring
  rw [hm, mul_add, mul_add]
  exact (oc_cost (a := a) (b := b) (d := d) (c := c) (e := e) (f := f) x hk hl).trans
    (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right ((le_max_left B C).trans (le_max_right A _)) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right ((le_max_right B C).trans (le_max_right A _))
      (mul_nonneg ht (sq_nonneg _))))

/-- The column maximum in the first line of (5D.3) at transverse order zero. -/
theorem self_oc_zero (a d f : ℝ) (x : Fin 3 → E) :
    ‖a • x 0‖ ^ 2 + ‖d • x 0 + f • x 2‖ ^ 2 ≤
      max (a ^ 2 + 3 * d ^ 2 / 2) (3 * f ^ 2) * selfBlockMass x := by
  have h (u w : E) : ‖u + w‖ ^ 2 ≤ 3 / 2 * ‖u‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u w) 2,
      sq_nonneg (‖u‖ - 2 * ‖w‖)]
  let A := a ^ 2 + 3 * d ^ 2 / 2
  let C := 3 * f ^ 2
  have h₀ : 0 ≤ max A C := le_trans (by unfold A; positivity) (le_max_left _ _)
  refine (add_le_add le_rfl (h _ _)).trans ?_
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, selfBlockMass]
  change _ ≤ max A C * _
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left A C) (sq_nonneg ‖x 0‖)
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right A C) (sq_nonneg ‖x 2‖)
  have h₃ := mul_nonneg h₀ (sq_nonneg ‖x 1‖)
  generalize max A C = K at h₁ h₂ h₃ ⊢
  unfold A at h₁
  unfold C at h₂
  linarith only [h₁, h₂, h₃]

end HarmonicMap
