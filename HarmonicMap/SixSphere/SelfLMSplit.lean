module

public import HarmonicMap.Defs.SelfLM
import HarmonicMap.SixSphere.SelfModeSplit
import Mathlib.Tactic.NormNum

/-!
# Splitting a quadratic field into three columns

III.6B.2 of `main.tex`, (EV5). The normalized raising and lowering
coordinates and the tangential remainder account for the full mass.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The angular degrees and mass identity for the three columns of (EV5). -/
theorem self_lm_split {B : 𝓑} (h : ∀ k, B k ∈ sphericalHarmonic 5 2) :
    selfLBLower B ∈ sphericalHarmonic 5 1 ∧
    selfLBUpper B ∈ sphericalHarmonic 5 3 ∧
    (∀ k, selfLMTangent B k ∈ sphericalHarmonic 5 2) ∧
    (∑ k, ‖B k‖ ^ 2) = ‖selfLBUpper B‖ ^ 2 + ‖selfLBLower B‖ ^ 2 +
      ∑ k, ‖selfLMTangent B k‖ ^ 2 := by
  obtain ⟨hu, hl, -, -, -, -, ht, -, -, -, -, -, -, -, -, hm⟩ := self_mode_split 1 h
  have hv : selfModeV 2 = Real.sqrt (((1 : ℕ) + 4 : ℝ) / (2 * (1 : ℕ) + 4)) := by
    norm_num [selfModeV]
  unfold selfLMTangent selfLBLower
  rw [hv]
  exact ⟨hl, hu, ht, hm⟩

end HarmonicMap
