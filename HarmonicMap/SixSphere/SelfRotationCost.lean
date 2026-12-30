module

public import HarmonicMap.SixSphere.SelfRotationPartial
public import HarmonicMap.SixSphere.SelfRotationDouble

/-!
# Combining the rotation swap bounds

III.1.18, `main.tex` lines 8782–8818. Keep one term for all entries,
one for the first six slices and one for off-diagonal pairs among them.
This also applies to a quadratic supported on mixed pairs only.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "I" => Fin 7

private theorem rotation_switch (f : I → I → I → ℝ) (s : Finset I) :
    (∑ i, ∑ h ∈ s, ∑ d, f i h d) = ∑ d, ∑ i, ∑ h ∈ s, f i h d := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

private theorem rotation_switch_four (f : I → I → I → I → ℝ) :
    (∑ h, ∑ i, ∑ l, ∑ d, f h i l d) = ∑ d, ∑ h, ∑ i, ∑ l, f h i l d := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun h _ => rotation_switch (f h) univ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem rotation_identity_cost {b : I → I → ℝ} (hb : ∀ i, ∑ h, b i h ^ 2 ≤ 1)
    (F : I → I → I → E) :
    (∑ h, ∑ i, ∑ c, ∑ d, ‖b i h • F i c d‖ ^ 2) ≤ ∑ i, ∑ c, ∑ d, ‖F i c d‖ ^ 2 := by
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_sum, ← sum_mul]
  exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (hb i)

private theorem rotation_partial_cost {b : I → I → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1) (hl : ∀ i, b i (Fin.last 6) = 0)
    (F : I → I → I → E) :
    (∑ h, ((∑ i, ∑ l, ∑ d, ⟪b i h • F i l d, b l h • F l i d⟫)
      + ∑ i, ∑ d, ‖b i h • F i h d‖ ^ 2)) ≤
      ∑ i, ∑ l ∈ univ.erase (Fin.last 6), ∑ d, ‖F i l d‖ ^ 2 := by
  simp only [sum_add_distrib, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  rw [rotation_switch_four,
    rotation_switch (fun h i d => b i h ^ 2 * ‖F i h d‖ ^ 2) univ,
    rotation_switch _ (univ.erase _),
    ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  simpa only [mul_assoc, mul_left_comm, mul_comm] using self_rotation_partial hb hb' hl
    (fun i l => F i l d)

/-- The total cost before using the lower bound for the sixth axis or the
edge estimate. Entries involving the seventh direction make no direct
contribution to the last sum. -/
theorem self_rotation_cost {b : I → I → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hb' : ∀ i, ∑ h, b i h ^ 2 ≤ 1)
    (hl : ∀ i, b i (Fin.last 6) = 0) (F : I → I → I → E)
    (hs : ∀ i c d, F i c d = F i d c) :
    let X := fun h i c d => b i h • F i c d
    let M := fun h => ∑ i, ∑ c, ∑ d, ‖X h i c d‖ ^ 2
    let P := fun h => (∑ i, ∑ l, ∑ d, ⟪X h i l d, X h l i d⟫) + ∑ i, ∑ d, ‖X h i h d‖ ^ 2
    let D := fun h => ∑ i, ∑ l, ⟪X h i h l, X h l h i⟫
    (∑ h, (M h + 2 * P h + 2 * D h)) ≤
      (∑ i, ∑ c, ∑ d, ‖F i c d‖ ^ 2) +
      2 * (∑ i, ∑ l ∈ univ.erase (Fin.last 6), ∑ d, ‖F i l d‖ ^ 2) +
      ∑ i, ∑ h, ∑ l, (if h ≠ l ∧ h ≠ Fin.last 6 ∧ l ≠ Fin.last 6 then
        (b i h ^ 2 + b i l ^ 2) * ‖F i h l‖ ^ 2 else 0) := by
  intro X M P D
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add (add_le_add (rotation_identity_cost hb' F)
    (mul_le_mul_of_nonneg_left (rotation_partial_cost hb hb' hl F) (by norm_num))) ?_
  simpa only [D, X, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm,
    mul_comm] using
    self_rotation_double hb hl F hs

end HarmonicMap
