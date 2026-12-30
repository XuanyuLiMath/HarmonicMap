module

public import HarmonicMap.SixSphere.SelfZonalSecond
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two derivative squares in (5C.2)

III.5C.1 of `main.tex`. Retain degrees two and four of (2D.5),
absorbing the square root of the fourth eigenvalue into the second row.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two low rows give a lower bound for the radius-weighted derivative integral. -/
theorem self_fe_squares (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt F (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := selfZonalCoeff ν F
    (selfZonalT 2 * A 2 - selfZonalU 2 * A 4) ^ 2 / 14 +
      (40 / 11 * A 4 - selfZonalU 2 / 6 * A 2 - selfZonalU 4 / 6 * A 6) ^ 2 ≤
        ∫ t, (1 - t ^ 2) * D t ^ 2 ∂ν := by
  intro ν A
  have hs := self_zonal_second a ha hF hD hd
  refine le_of_eq_of_le ?_ (sum_le_hasSum ({1, 3} : Finset ℕ) (fun _ _ => by positivity) hs)
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
  change _ = selfZonalRow A 2 ^ 2 / (((1 : ℕ) + 1 : ℝ) * ((1 : ℕ) + 6 : ℝ)) +
    selfZonalRow A 4 ^ 2 / (((3 : ℕ) + 1 : ℝ) * ((3 : ℕ) + 6 : ℝ))
  norm_num [selfZonalRow, self_zonal_table.2.2.1, show selfZonalU 0 = 0 by norm_num [selfZonalU]]
  ring

end HarmonicMap
