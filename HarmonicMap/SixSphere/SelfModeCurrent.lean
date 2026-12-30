module

public import HarmonicMap.SixSphere.SelfModeSplit
import HarmonicMap.SixSphere.SelfModeScalar

/-!
# Rotation form in the three angular components

III.2C.1, `main.tex` lines 11214–11248. The quadratic form of the
rotation on vector degree i + 1 has coefficients −(i + 1), i + 5
and 1 in the raising, lowering and tangential spaces.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The current contribution from each positive angular degree. -/
theorem self_mode_current (i : ℕ) (B : 𝔽 → 𝔽) :
    let b := fun a => harmonicProj 5 (i + 1) fun η => B η a
    let p := ∑ a, degreeStep 5 (i + 2) a (b a)
    let q := ∑ a, degreeStep 5 i a (b a)
    let u := Real.sqrt (((i.succ : ℝ) + 1) / (2 * (i.succ : ℝ) + 6))
    let v := Real.sqrt (((i : ℝ) + 4) / (2 * i + 4))
    let φ := u⁻¹ • p
    let ψ := v⁻¹ • q
    let A := fun a => u⁻¹ • degreeStep 5 (i + 1) a φ
    let L := fun a => v⁻¹ • degreeStep 5 (i + 1) a ψ
    let N := fun a => b a - (A a + L a)
    degreeCurrent 5 (i + 1) B =
      -((i : ℝ) + 1) * ‖φ‖ ^ 2 + ((i : ℝ) + 5) * ‖ψ‖ ^ 2 + ∑ a, ‖N a‖ ^ 2 := by
  intro b p q u v φ ψ A L N
  have hb (a : Fin 6) : b a ∈ sphericalHarmonic 5 (i + 1) := harmonicProj_mem _ _ _
  obtain ⟨_, _, hp, hq, _, _, _, _, _, _, _, _, _, _, _, hm⟩ := self_mode_split i hb
  change u • φ = p at hp
  change v • ψ = q at hq
  change (∑ a, ‖b a‖ ^ 2) = ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 + ∑ a, ‖N a‖ ^ 2 at hm
  rw [degreeCurrent_succ, vector_ladder i hb]
  change (∑ a, ‖b a‖ ^ 2) + (2 * (i : ℝ) + (5 : ℕ) - 1) * ‖q‖ ^ 2 -
      (2 * (i : ℝ) + (5 : ℕ) + 3) * ‖p‖ ^ 2 = _
  have hp₂ : ‖p‖ ^ 2 = u ^ 2 * ‖φ‖ ^ 2 := by
    rw [← hp, norm_smul u φ, mul_pow, Real.norm_eq_abs, sq_abs]
  have hq₂ : ‖q‖ ^ 2 = v ^ 2 * ‖ψ‖ ^ 2 := by
    rw [← hq, norm_smul v ψ, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hm, hp₂, hq₂]
  exact self_mode_scalar i (‖φ‖ ^ 2) (‖ψ‖ ^ 2) _

end HarmonicMap
