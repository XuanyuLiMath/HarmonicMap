module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The continuous strong profile in (2B.2)

III.2A.3 and III.2B.3, `main.tex` lines 10651 and 11096–11106.
The trial coefficient contains a factor of the squared radius.
Cancel it against the reciprocal in the strong profile to extend
their product continuously through both poles.
-/

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- The polynomial profile agrees with the moment expression at positive squared radius. -/
theorem self_adjacent_profile (m b : 𝔽) :
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let q := fun t => x t - 1 / 7
    let V := fun s : ℝ => 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let Pb := fun t => m + ((s t)⁻¹ - 5 / 4) • b
    let Pq := fun t => m + (21 / 8 * q t) • b
    let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * (s t) ^ 2) •
      (s t • m + (1 - 1.25 * s t) • b)
    let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • Pq t +
      (45 * (-1 + 9.4 * x t - 7.2 * x t ^ 2)) • b
    Continuous E ∧ ∀ t, 0 < s t → W t = V (s t) • Pb t ∧
      E t = (2 * V (s t)) • Pb t + (62.4 : ℝ) • Pq t +
        (45 * (-1 + 9.4 * x t - 7.2 * x t ^ 2)) • b := by
  intro x s q V Pb Pq W E
  constructor
  · unfold E W Pq q s x
    fun_prop
  intro t hs
  have hp : s t • Pb t = s t • m + (1 - 1.25 * s t) • b := by
    unfold Pb
    rw [smul_add, smul_smul, mul_sub, mul_inv_cancel₀ hs.ne',
      show s t * (5 / 4) = 1.25 * s t by ring]
  have hV : (30.15375 - 3.2385 * s t - 0.14025 * (s t) ^ 2) * s t = V (s t) := by
    unfold V
    ring
  have hW : W t = V (s t) • Pb t := by
    unfold W
    rw [← hp, smul_smul, hV]
  refine ⟨hW, ?_⟩
  unfold E
  rw [hW, smul_smul]

end HarmonicMap
