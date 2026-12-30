module

public import HarmonicMap.SixSphere.SelfXYTwoRotation
import HarmonicMap.SixSphere.SelfModeProjection

/-!
# Angular contraction of the current

III.2C.1 and III.4C.2, (2C.2) and (4C.4) of `main.tex`.
The current in vector degree i + 1 contracts into the two neighboring
scalar degrees. When i = 0 the lower term is the constant mode.
-/

open Metric
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- Recombine the rotation factors for the raising and lowering contractions. -/
theorem self_aw_four_current (i : ℕ) {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) :
    let b := fun a => harmonicProj 5 (i + 1) (fun η : 𝕋 => B η a)
    let p := ∑ a, degreeStep 5 (i + 2) a (b a)
    let q := ∑ a, degreeStep 5 i a (b a)
    (∑ a, sphereMul 5 (EuclideanSpace.single a 1)
      (harmonicProj 5 (i + 1) (fun η : 𝕋 => currentOperator B η a))) =
      (-((i : ℝ) + 1)) • p + ((i : ℝ) + 5) • q := by
  intro b p q
  let c := fun a => harmonicProj 5 (i + 1) (fun η : 𝕋 => currentOperator B η a)
  have hc (a) : c a ∈ sphericalHarmonic 5 (i + 1) := harmonicProj_mem 5 _ _
  obtain ⟨hp, hq⟩ := self_xy_two_rotation i hB
  exact (self_mode_neighbours i hc).trans (congrArg₂ (· + ·) hp hq)

end HarmonicMap
