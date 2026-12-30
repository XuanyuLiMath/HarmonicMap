module

public import HarmonicMap.SixSphere.SelfModeSplit
public import HarmonicMap.Defs.SelfMode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong angular norms used by the rows of (AW3)

III.4E.2 of `main.tex`. For a fixed strong degree, the raising and
lowering contractions are two orthogonal coordinates from III.2C.1.
The projected norms below have the same normalization as the costs
in (AW3).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The two modes of one strong degree cost at most its full squared norm. -/
theorem self_wh_modes (i : ℕ) {b : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 (i + 1)) :
    let P := ∑ k, degreeStep 5 (i + 2) k (b k)
    let Q := ∑ k, degreeStep 5 i k (b k)
    ‖(selfModeU (i + 1))⁻¹ • P‖ ^ 2 + ‖(selfModeV (i + 1))⁻¹ • Q‖ ^ 2 ≤ ∑ k, ‖b k‖ ^ 2 := by
  intro P Q
  have hv : selfModeV (i + 1) = Real.sqrt (((i : ℝ) + 4) / (2 * i + 4)) := by
    simp only [selfModeV, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  rw [hv]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, he⟩ := self_mode_split i hb
  rw [he]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

end HarmonicMap
