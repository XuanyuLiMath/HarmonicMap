module

public import HarmonicMap.SixSphere.SelfModeSplit
public import HarmonicMap.Defs.SelfMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The normalized quadratic lowering mass

III.5G.2 of `main.tex`. The last column of (TM) is charged at half weight.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Both the complementary mass and the discounted input are nonnegative. -/
theorem self_ec_lower_mass {B : Fin 6 → 𝓛} (hb : ∀ k, B k ∈ sphericalHarmonic 5 2) :
    let L := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B k))
    let X := ∑ k, ‖B k‖ ^ 2
    ‖L‖ ^ 2 ≤ X ∧ 0 ≤ X - 0.5 * ‖L‖ ^ 2 := by
  intro L X
  have h₁ : ‖L‖ ^ 2 ≤ X := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ := self_mode_split 1 hb
    have hv : selfModeV 2 = Real.sqrt (((1 : ℕ) + 4 : ℝ) / (2 * (1 : ℕ) + 4)) := by
      norm_num [selfModeV]
    unfold L X
    rw [hv, hm]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _))
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  exact ⟨h₁, by linarith only [h₁, sq_nonneg ‖L‖]⟩

end HarmonicMap
