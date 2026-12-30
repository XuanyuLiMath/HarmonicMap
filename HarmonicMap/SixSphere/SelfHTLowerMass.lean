module

public import HarmonicMap.SixSphere.SelfModeSplit
public import HarmonicMap.Defs.SelfMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The normalized cubic lowering mass

III.5B.3–4 of `main.tex`. The input of (HT4) splits into the raising
and tangential masses and five eighths of the lowering mass.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Both the complementary mass and the discounted input are nonnegative. -/
theorem self_ht_lower_mass {B : Fin 6 → 𝓛} (hb : ∀ k, B k ∈ sphericalHarmonic 5 3) :
    let L := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (B k))
    let X := ∑ k, ‖B k‖ ^ 2
    ‖L‖ ^ 2 ≤ X ∧ 0 ≤ X - 0.375 * ‖L‖ ^ 2 := by
  intro L X
  have h₁ : ‖L‖ ^ 2 ≤ X := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ := self_mode_split 2 hb
    have hv : selfModeV 3 = Real.sqrt (((2 : ℕ) + 4 : ℝ) / (2 * (2 : ℕ) + 4)) := by
      norm_num [selfModeV]
    unfold L X
    rw [hv, hm]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _))
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  exact ⟨h₁, by linarith only [h₁, sq_nonneg ‖L‖]⟩

end HarmonicMap
