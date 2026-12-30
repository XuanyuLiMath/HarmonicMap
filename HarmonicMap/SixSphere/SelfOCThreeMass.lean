module

public import HarmonicMap.SixSphere.SelfWHModes

/-!
# Angular masses in the odd pairing

III.5E.1 of `main.tex`. The lowering and raising contractions
refer to orthogonal components. The remaining mass is tangential.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Nonnegative masses in the one-to-two comparison. -/
theorem self_oc_three_mass {x y : Fin 6 → 𝓛} (hx : ∀ k, x k ∈ sphericalHarmonic 5 1)
    (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    let L := (selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (x k))
    let A := (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (y k))
    let Y := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (y k))
    0 ≤ (∑ k, ‖x k‖ ^ 2) - ‖L‖ ^ 2 ∧
      0 ≤ (∑ k, ‖y k‖ ^ 2) - ‖A‖ ^ 2 - ‖Y‖ ^ 2 := by
  intro L A Y
  constructor
  · exact sub_nonneg.mpr (le_trans (le_add_of_nonneg_left (sq_nonneg _)) (self_wh_modes 0 hx))
  · rw [sub_sub]
    exact sub_nonneg.mpr (self_wh_modes 1 hy)

end HarmonicMap
