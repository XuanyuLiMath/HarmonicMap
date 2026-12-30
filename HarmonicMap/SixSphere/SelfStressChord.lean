module

public import HarmonicMap.SixSphere.SelfStressSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chord bounds in the small spread interval

In `main.tex` III.1.16, lines 8477–8497, clear the positive denominators
in the two bounds from (EA) and the reciprocal estimate. Each resulting
quartic lies above its chord in the square root variable.
-/

public section

namespace HarmonicMap

private theorem stress_chord_poly {t : ℝ} (ht : 0.6928 ≤ t) (ht' : t ≤ 0.84) :
    0.0507 ≤ t ^ 2 / 6 * (1 - (7 * t / 6) ^ 2 / (2 - 5 * t / 6) ^ 2) ∧
      0.0063 * (t ^ 2 / 6) / ((1 - t) * (1 + t / 6)) ≤
        0.00148 + 0.069 * (t ^ 2 / 6 - 0.08) := by
  have ht0 : 0 ≤ t := by linarith only [ht]
  -- The difference from each chord is a nonnegative combination of these three terms.
  have h := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht')
  have h₁ := mul_nonneg h ht0
  have h₂ := mul_nonneg h (sq_nonneg t)
  constructor
  · have hden : 0 < 2 - 5 * t / 6 := by linarith only [ht']
    rw [mul_sub, mul_one, ← mul_div_assoc, le_sub_comm, div_le_iff₀ (by positivity)]
    linarith only [ht, ht', h, h₁, h₂]
  · have hden : 0 < 1 - t := by linarith only [ht']
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht, ht', h, h₁, h₂]

/-- The lower pair contribution and upper correction cost used together in (S5). -/
theorem self_stress_chord {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hd : 0.08 ≤ spread x) (hd' : spread x ≤ 0.1176) :
    0.0507 ≤ spread x * pairRatio x ∧
      correctionMass 0.030 x ≤ 0.00148 + 0.069 * (spread x - 0.08) := by
  let t := Real.sqrt (6 * spread x)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 6 * spread x := Real.sq_sqrt (by linarith only [hd])
  have ht : 0.6928 ≤ t := le_of_sq_le_sq (by linarith only [ht2, hd]) ht0
  have ht' : t ≤ 0.84 := le_of_sq_le_sq (by linarith only [ht2, hd']) (by norm_num)
  have h := stress_chord_poly ht ht'
  rw [show t ^ 2 / 6 = spread x by linarith only [ht2]] at h
  obtain ⟨_, hR, hT⟩ := self_stress_small hs hd'
  exact ⟨h.1.trans hR, hT.trans h.2⟩

end HarmonicMap
