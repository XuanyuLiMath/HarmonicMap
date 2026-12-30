module

public import HarmonicMap.SixSphere.SelfModeRotation
import HarmonicMap.SixSphere.SelfXYTwoRotation
import Mathlib.Tactic.Ring

/-!
# Current contributions at a fixed scalar degree

III.2C.1 and III.4C.2, (2C.2) and (4C.4) of `main.tex`.
At scalar degree i + 1 the two inputs have degrees i and i + 2.
The constant input contributes zero.
-/

open Metric
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- The raising and lowering factors of the current at scalar degree i + 1. -/
theorem self_aw_four_steps (i : ℕ) {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) :
    let b := fun n a => harmonicProj 5 n (fun η : 𝕋 => B η a)
    let c := fun n a => harmonicProj 5 n (fun η : 𝕋 => currentOperator B η a)
    (∑ a, degreeStep 5 (i + 1) a (c i a)) =
        (-(i : ℝ)) • (∑ a, degreeStep 5 (i + 1) a (b i a)) ∧
      (∑ a, degreeStep 5 (i + 1) a (c (i + 2) a)) =
        ((i : ℝ) + 6) • (∑ a, degreeStep 5 (i + 1) a (b (i + 2) a)) := by
  intro b c
  constructor
  · cases i with
    | zero =>
      simp only [c, self_mode_rotation_zero hB, map_zero, Finset.sum_const_zero,
        Nat.cast_zero, neg_zero, zero_smul]
    | succ i =>
      exact (self_xy_two_rotation i hB).1.trans
        (congrArg (fun t : ℝ => (-t) • (∑ a, degreeStep 5 (i + 2) a (b (i + 1) a)))
          (Nat.cast_succ i).symm)
  · have hs : (i : ℝ) + 6 = ((i + 1 : ℕ) : ℝ) + 5 := by
      rw [Nat.cast_succ]
      ring
    exact (self_xy_two_rotation (i + 1) hB).2.trans
      (congrArg (fun t : ℝ => t • (∑ a, degreeStep 5 (i + 1) a (b (i + 2) a))) hs.symm)

end HarmonicMap
