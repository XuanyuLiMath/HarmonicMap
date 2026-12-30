module

public import HarmonicMap.SixSphere.SelfStressSmall
import HarmonicMap.SixSphere.Exclusion
import HarmonicMap.SixSphere.LastScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positivity in the second full stress test

In `main.tex` III.1.16, lines 8455–8466, the pair contribution pays
the correction cost in the numerator even with the simpler linear
bound on this cost. Use the absolute bound for the remaining loss.
-/

public section

namespace HarmonicMap

/-- Row II excludes spread at most 0.08, including the constant frame. -/
theorem self_stress_second {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hd : spread x ≤ 0.08)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44) :
    let T := correctionMass 0.0475 x
    0 < 1.92 / (1 - 0.2407 * z) - 1.906 - 0.0103 * z - 0.0402 * spread x - 2.04 * T +
      ((0.0597 - 0.0328 + 0.0324 + 0.308 * spreadGain x + 0.113 * pairRatio x) * spread x
        - 2.06 * T) / z := by
  intro T
  obtain ⟨hx, hR⟩ := self_stress_small_two hs hd
  have hl (i) : 0.307 ≤ x i := (hx i).1
  have hd0 := spread_nonneg x
  have hT : T ≤ 0.05146 * spread x := by
    refine (correctionMass_le_div 0.0475 (by norm_num) hl).trans ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hd0]
  have hT' : T ≤ 0.0037 := correctionMass_le_II hl hs hd
  have hA : 0 ≤ spreadGain x := by unfold spreadGain; positivity
  have hw : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have hbase : 1.92 + 0.0103 * z ≤ 1.92 / (1 - 0.2407 * z) := by
    rw [le_div_iff₀ hw]
    linarith only [hz, sq_nonneg z]
  refine add_pos_of_pos_of_nonneg (by linarith only [hbase, hd, hT']) (div_nonneg ?_ hz.le)
  linarith only [hd0, hR, hT, mul_nonneg hA hd0]

end HarmonicMap
