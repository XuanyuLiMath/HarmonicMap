module

public import HarmonicMap.SixSphere.SelfWJTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gradient contributions to the degree-two diagonal

III.4E.4, `main.tex` lines 15500–15547. Above squared height one half
the weighted bound in (WJ2) controls the even contribution. An affine
identity then gives the odd contribution from the same estimate.
-/

public section

namespace HarmonicMap

/-- Lower bounds for both parities, with the improved rates on the two high ranges. -/
theorem self_wd_gradient {r x N σ A : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (he : r ^ 2 = 1 - x)
    (hs : 0 ≤ σ) (hN : 0 ≤ N) (ha : 0 < A) (hA : N ≤ A * σ) (hj : N ≤ selfWJA r * σ) :
    let E := 12 / r ^ 2 - 11.26
    let O := 8 / r ^ 2 - 2
    0.74 ≤ E ∧ 6 ≤ O ∧
      (0.4 ≤ x → 8.74 / A * N ≤ E * σ ∧ 11.33 / A * N ≤ O * σ) ∧
      (0.5 ≤ x → 0.0085 * N ≤ E * σ ∧ (0.005666 + 5.506 / A) * N ≤ O * σ) := by
  intro E O
  have h₀ : 0.74 ≤ E := by
    unfold E
    rw [le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_pos hr)]
    linarith only [he, hx]
  have ho : 3 * O = 2 * E + 16.52 := by
    unfold O E
    ring
  have hc (c : ℝ) (hc : 0 ≤ c) : c / A * N ≤ c * σ := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mpr (by rwa [mul_comm σ])) hc
  refine ⟨h₀, by linarith only [h₀, ho], ?_, ?_⟩
  · intro h
    have hE : 8.74 ≤ E := by
      unfold E
      rw [le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_pos hr)]
      linarith only [he, h]
    have hO : 11.33 ≤ O := by linarith only [hE, ho]
    exact ⟨(hc _ (by norm_num)).trans (mul_le_mul_of_nonneg_right hE hs),
      (hc _ (by norm_num)).trans (mul_le_mul_of_nonneg_right hO hs)⟩
  · intro h
    have hw : 0.0085 * selfWJA r ≤ E := (self_wj_two hr.le hx he).2.1 h hr
    have hE : 0.0085 * N ≤ E * σ := by
      linarith only [hj, mul_le_mul_of_nonneg_right hw hs]
    refine ⟨hE, ?_⟩
    linarith only [hE, hc 5.506 (by norm_num), congrArg (fun u => u * σ) ho, hN, hs]

end HarmonicMap
