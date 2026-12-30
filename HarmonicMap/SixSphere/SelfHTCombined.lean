module

public import HarmonicMap.SixSphere.SelfHTAbsorb
public import HarmonicMap.SixSphere.SelfHTTraceInputs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Collecting the internal interactions in (HT)

III.5B.2 of `main.tex`. Here A and E are the angular mass and energy.
The sign of the derivative term uses the field as the first argument.
-/

public section

namespace HarmonicMap

private theorem ht_trace_cost {A E d t I : ℝ}
    (ha : 0 ≤ A) (he : 0 ≤ E) (hd : 0 ≤ d) (hd' : d ≤ 2.82 * Real.sqrt t)
    (hi : I ^ 2 ≤ 1.25 * E * (d ^ 2 * A)) :
    |2 * I| ≤ 6.306 * Real.sqrt t * Real.sqrt E * Real.sqrt A := by
  have h : |I| ≤ Real.sqrt 1.25 * Real.sqrt E * d * Real.sqrt A := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.25),
      Real.sq_sqrt he, Real.sq_sqrt ha, mul_assoc (1.25 * E)]
    exact hi
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (Real.sqrt 1.25 * Real.sqrt E * (2.82 * Real.sqrt t) * Real.sqrt A) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd' (by positivity)) (by positivity))) (by norm_num)
    _ = 2 * 2.82 * Real.sqrt 1.25 * Real.sqrt t * Real.sqrt E * Real.sqrt A := by ring
    _ ≤ _ := by gcongr; exact self_ht_trace_rates

/-- Reserve the two positive terms of (HT) after paying all three signed interactions. -/
theorem self_ht_combined {A E D s t d P I R K : ℝ}
    (ha : 0 ≤ A) (he : 32 * A ≤ E) (hs : 0 < s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hd' : d ≤ 2.82 * Real.sqrt t)
    (hp : |P| ≤ 43.5 * Real.sqrt t * A) (hi : I ^ 2 ≤ 1.25 * E * (d ^ 2 * A))
    (hr : |R| ≤ 2 * t * A + 4 * D) :
    (K + 7.68 * t / s) * A + (2.35 + t / s) * D ≤
      (K + 72.4 * s) * A + t / s * E + (6.35 + t / s) * D + (P + 2 * I - R) := by
  have he' : 0 ≤ E := le_trans (by positivity) he
  have ht' := ht_trace_cost ha he' hd hd' hi
  have h := self_ht_absorb ha he hs hs' ht
  linarith only [h, ht', hp, hr, neg_le_abs P, neg_le_abs (2 * I), le_abs_self R]

end HarmonicMap
