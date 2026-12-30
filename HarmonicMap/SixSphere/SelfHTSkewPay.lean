module

public import HarmonicMap.SixSphere.SelfHTSkewMode
import Mathlib.Tactic.Linarith

/-!
# The derivative cost of the angular skew interaction

III.5B.2 of `main.tex`. Completing a square with derivative coefficient
four gives the required cost since the squared direction bound is below 32.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The skew pairing costs twice the spread on the field and four on its derivative. -/
theorem self_ht_skew_pay (b c : Fin 6 → 𝓛) {d : 𝔽} {z t : ℝ} (hz : z ^ 2 ≤ 1)
    (hd : ‖d‖ ^ 2 ≤ 31.7 * t) :
    |z * selfModeInteraction 0 (-d) d b c| ≤
      2 * t * (∑ k, ‖b k‖ ^ 2) + 4 * (∑ k, ‖c k‖ ^ 2) := by
  have hz' : |z| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs, one_pow]; exact hz)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hz').trans ((self_ht_skew_mode d b c).trans ?_)
  have hb : 0 ≤ ∑ k, ‖b k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ ∑ k, ‖c k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd' : ‖d‖ ^ 2 ≤ 32 * t := by linarith only [hd, sq_nonneg ‖d‖]
  have hs := sq_nonneg (‖d‖ * Real.sqrt (∑ k, ‖b k‖ ^ 2) - 8 * Real.sqrt (∑ k, ‖c k‖ ^ 2))
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hc] at hs
  linarith only [hs, mul_le_mul_of_nonneg_right hd' hb]

end HarmonicMap
