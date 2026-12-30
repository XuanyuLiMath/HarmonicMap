module

public import HarmonicMap.SixSphere.SelfWHInitial
import HarmonicMap.SixSphere.SelfWHStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rotation multipliers in higher angular degrees

III.4E.2, (AW3) in `main.tex` lines 15262–15281. Each eigenvalue is
n − 2 steps from its initial value. In degree three apply the increment
bound with the square root of the radius to retain the other factor.
-/

public section

namespace HarmonicMap

/-- The two multiplier bounds and the refined first bound at degree three. -/
theorem self_wh_multiplier (b Y α z : ℝ) (hR : selfWRSixR b Y ≤ 1 - 1.63 * α ^ 2)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) (n : ℕ) (hn : 3 ≤ n) :
    let r := Real.sqrt (1 - z ^ 2)
    let F := fun i => r * (selfAWC i b Y (z ^ 2) - α * z * selfAWU i (z ^ 2))
    |F (1 - (n : ℝ))| ≤ 2.14 * n + 13.12 ∧ |F ((n : ℝ) + 5)| ≤ 2.14 * n + 9.12 ∧
      (n = 3 → |F (1 - (n : ℝ))| ≤ 20.3 * Real.sqrt r) := by
  intro r F
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hz)
  have hr' : r ≤ 1 := le_of_sq_le_sq (by linarith only [hs, sq_nonneg z]) (by norm_num)
  have ht : Real.sqrt r ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hr'⟩
  have htz := (self_wh_radius (sq_nonneg z) hr hs).2.1
  rw [Real.sqrt_sq_eq_abs] at htz
  have hrt : r ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_of_le_one_right hr hr')
  have hrz := (mul_le_mul_of_nonneg_right hrt (abs_nonneg z)).trans htz
  have hR' : selfWRSixR b Y ≤ 1 := by linarith only [hR, sq_nonneg α]
  have step (i j : ℝ) : |F i| ≤ |F j| + 2.14 * |i - j| :=
    self_wh_step b Y α z r i j hR' hl hz hr hr' hrz
  obtain ⟨h₁, h₂, h₃⟩ := self_wh_initial b Y α z hR hl hz
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨(step _ (-1)).trans ?_, (step _ 7).trans ?_, ?_⟩
  · change |F (-1)| ≤ 17.4 at h₁
    rw [abs_of_nonpos (show 1 - (n : ℝ) - -1 ≤ 0 by linarith only [hn'])]
    linarith only [h₁]
  · change |F 7| ≤ 13.4 at h₂
    rw [abs_of_nonneg (show 0 ≤ (n : ℝ) + 5 - 7 by linarith only [hn'])]
    linarith only [h₂]
  · intro he
    let G := fun i => Real.sqrt r * (selfAWC i b Y (z ^ 2) - α * z * selfAWU i (z ^ 2))
    have h : |G (1 - (n : ℝ))| ≤ |G (-1)| + 2.14 * |1 - (n : ℝ) - -1| :=
      self_wh_step b Y α z (Real.sqrt r) _ _ hR' hl hz (Real.sqrt_nonneg _) ht htz
    rw [show |1 - (n : ℝ) - -1| = 1 by subst n; norm_num, mul_one] at h
    have eq (i : ℝ) : F i = Real.sqrt r * G i := by
      unfold F G
      rw [← mul_assoc, Real.mul_self_sqrt hr]
    rw [eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm (20.3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (h.trans h₃) (Real.sqrt_nonneg _)

end HarmonicMap
