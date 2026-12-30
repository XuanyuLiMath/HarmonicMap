module

public import HarmonicMap.Defs.SelfXY
public import HarmonicMap.SixSphere.SelfModeSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular energy of the two contractions in (XY2)

III.4C.1, `main.tex` lines 14601–14624. The decomposition of
III.2C.1 identifies the two weighted contractions with the energies
of the raising and lowering components of a single vector degree.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Both scalar contractions together use at most the angular energy of the input. -/
theorem self_xy_two_mass (i : ℕ) {b : Fin 6 → 𝓛}
    (hb : ∀ a, b a ∈ sphericalHarmonic 5 (i + 1)) :
    let p := ∑ a, degreeStep 5 (i + 2) a (b a)
    let q := ∑ a, degreeStep 5 i a (b a)
    selfXYRaise i * ‖p‖ ^ 2 + selfXYLower i * ‖q‖ ^ 2 ≤
      sphericalEigenvalue 5 (i + 1) * ∑ a, ‖b a‖ ^ 2 := by
  intro p q
  let u := Real.sqrt (((i.succ : ℝ) + 1) / (2 * (i.succ : ℝ) + 6))
  let v := Real.sqrt (((i : ℝ) + 4) / (2 * i + 4))
  let φ := u⁻¹ • p
  let ψ := v⁻¹ • q
  obtain ⟨_, _, hp, hq, _, _, _, _, _, _, _, _, _, _, _, hm⟩ := self_mode_split i hb
  change u • φ = p at hp
  change v • ψ = q at hq
  have hmass : ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 ≤ ∑ a, ‖b a‖ ^ 2 := by
    rw [hm]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have he : sphericalEigenvalue 5 (i + 1) = ((i : ℝ) + 1) * (i + 5) := by
    unfold sphericalEigenvalue
    push_cast
    ring
  have hu : selfXYRaise i * u ^ 2 = sphericalEigenvalue 5 (i + 1) := by
    unfold selfXYRaise u
    rw [Real.sq_sqrt (by positivity), he]
    push_cast
    field_simp
    ring
  have hv : selfXYLower i * v ^ 2 = sphericalEigenvalue 5 (i + 1) := by
    unfold selfXYLower v
    rw [Real.sq_sqrt (by positivity), he]
    field_simp
  rw [← hp, ← hq, norm_smul u φ, norm_smul v ψ, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← mul_assoc, ← mul_assoc, hu, hv,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left hmass (by rw [he]; positivity)

end HarmonicMap
