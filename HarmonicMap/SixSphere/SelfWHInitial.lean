module

public import HarmonicMap.SixSphere.SelfWHStart
public import HarmonicMap.SixSphere.SelfAWTwoDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Initial rotation multipliers in (AW3)

III.4E.2, `main.tex` lines 15262–15281. Combine the dual and axial
estimates at rotation eigenvalues −1 and 7. For the first degree-three
pairing, retain a square root of the radius outside the bound.
-/

public section

namespace HarmonicMap

private theorem wh_initial_split {C A x q r c u : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (hc : |r * C| ≤ c) (ha : A ^ 2 ≤ q * x) (hu : r * Real.sqrt x ≤ u) :
    |r * (C - A)| ≤ c + u * Real.sqrt q := by
  have h : |A| ≤ Real.sqrt (q * x) := Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  rw [mul_comm q x, Real.sqrt_mul hx] at h
  rw [mul_sub]
  refine (abs_sub _ _).trans (add_le_add hc ?_)
  rw [abs_mul, abs_of_nonneg hr]
  refine (mul_le_mul_of_nonneg_left h hr).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)

/-- Initial bounds and the refined degree-three estimate before the angular factors. -/
theorem self_wh_initial (b Y α z : ℝ) (hR : selfWRSixR b Y ≤ 1 - 1.63 * α ^ 2)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) :
    let r := Real.sqrt (1 - z ^ 2)
    let F := fun i => selfAWC i b Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    |r * F (-1)| ≤ 17.4 ∧ |r * F 7| ≤ 13.4 ∧ |Real.sqrt r * F (-1)| + 2.14 ≤ 20.3 := by
  intro r F
  have hx := sq_nonneg z
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hz)
  have hr' : r ≤ 1 := le_of_sq_le_sq (by linarith only [hs, hx]) (by norm_num)
  have hu : r * Real.sqrt (z ^ 2) ≤ 0.5 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, hs, Real.sq_sqrt hx]
    linarith only [sq_nonneg (z ^ 2 - 0.5)]
  obtain ⟨hv, hw, hk⟩ := self_wh_radius hx hr hs
  obtain ⟨hc, hd⟩ := self_aw_two_dual b Y _ hx hz
  obtain ⟨ha, he⟩ := self_aw_two_axial α z hz
  obtain ⟨h₁, h₂, h₃⟩ := self_wh_start (sq_nonneg α) hl
  have h₀ : 0 ≤ selfWRSixR b Y := by unfold selfWRSixR; positivity
  have hC : |selfAWC (-1) b Y (z ^ 2)| ≤ Real.sqrt (190 * (1 - 1.63 * α ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have hp : 190 - 170 * z ^ 2 + 70 * (z ^ 2) ^ 2 ≤ 190 := by
      linarith only [hx, mul_nonneg hx (sub_nonneg.mpr hz)]
    exact hc.trans (mul_le_mul hp hR h₀ (by norm_num))
  have hD : |r * selfAWC 7 b Y (z ^ 2)| ≤ Real.sqrt (89 * (1 - 1.63 * α ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, mul_pow]
    refine (mul_le_mul_of_nonneg_left hd (sq_nonneg r)).trans ?_
    rw [hs, ← mul_assoc]
    exact mul_le_mul hv hR h₀ (by norm_num)
  have hC' {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
      |t * selfAWC (-1) b Y (z ^ 2)| ≤ Real.sqrt (190 * (1 - 1.63 * α ^ 2)) := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans hC
  refine ⟨(wh_initial_split hr hx (hC' hr hr') ha hu).trans h₁.le,
    (wh_initial_split hr hx hD he hu).trans h₂.le, ?_⟩
  have ht := Real.sqrt_nonneg r
  rcases le_total (z ^ 2) 0.25 with h | h
  · have ht' : Real.sqrt r ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hr'⟩
    have hq : Real.sqrt r * Real.sqrt (z ^ 2) ≤ 0.5 :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht').trans
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [h]⟩)
    have hl₁ := (wh_initial_split ht hx (hC' ht ht') ha hq).trans h₁.le
    unfold F
    linarith only [hl₁]
  · have hc' : |Real.sqrt r * selfAWC (-1) b Y (z ^ 2)| ≤
        0.94 * Real.sqrt (190 * (1 - 1.63 * α ^ 2)) := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_mul (hk h) hC (abs_nonneg _) (by norm_num)
    exact (add_le_add_left (wh_initial_split ht hx hc' ha hw) 2.14).trans h₃.le

end HarmonicMap
