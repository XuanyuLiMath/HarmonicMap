module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Analysis.HarmonicLadder

/-!
# The cubic coordinate multiplier on the angular sphere

III.2C.2–3, `main.tex` lines 11330–11334 and 11373–11383. The degree-three
ladder bounds give both the lower projection and the full coordinate moment.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The degree-two part and total mass of a cubic multiplied by a unit coordinate. -/
theorem self_multiplier_cubic {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 3)
    (a : 𝔽) (ha : ‖a‖ = 1) :
    ‖dirStep 5 2 a φ‖ ^ 2 ≤ (18 / 80) * ‖φ‖ ^ 2 ∧
      ‖sphereMul 5 a φ‖ ^ 2 ≤ (11 / 24) * ‖φ‖ ^ 2 := by
  have hm := sphere_harmonicLadder ha
  refine ⟨?_, hm.norm_sq_three_le hφ⟩
  rw [show (18 : ℝ) / 80 = 9 / 40 by norm_num]
  exact hm.down_three_le hφ (dirStep_mem 4 a φ) (dirStep_mem 2 a φ)
    (sphereMul_eq_dirStep_add (l := 2) a hφ).1

end HarmonicMap
