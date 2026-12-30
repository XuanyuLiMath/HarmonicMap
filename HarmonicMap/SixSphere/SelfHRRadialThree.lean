module

public import HarmonicMap.SixSphere.SelfOddProfiles
import HarmonicMap.SixSphere.SelfWHOneGram
import Mathlib.Tactic.Ring

/-!
# The normalized third radial factor

III.3B.3 of `main.tex`, (DE5). Orthogonality to the radius and
to its product with height eliminates the lower round degrees.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Lower moment conditions, unit norm and mean of the third radial factor in (DE5). -/
theorem self_hr_radial_three (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let d := Real.sqrt (32 / 2079)
    let f := fun z => r z * (z ^ 2 - 1 / 9) / d
    (∀ n : ℕ, n < 2 → (∫ z, f z * (z ^ n * r z) ∂ν) = 0) ∧
      (∫ z, f z ^ 2 ∂ν) = 1 ∧
      (∫ z, f z ∂ν) = (75 * Real.pi / 256) / (72 * d) := by
  intro ν r d f
  obtain ⟨-, -, hs, -, h₀, -, -, hm, -⟩ := self_odd_profiles a ha
  refine ⟨?_, hs, hm⟩
  intro n hn
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · refine Eq.trans ?_ h₀
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change f z * (z ^ 0 * r z) = r z * f z
    rw [pow_zero, one_mul, mul_comm]
  · have h₁ : (∫ z, r z * z * (r z * (z ^ 2 - 1 / 9)) ∂ν) = 0 :=
      (self_wh_one_gram a ha).2.2.2.2.2
    calc
      _ = (∫ z, r z * z * (r z * (z ^ 2 - 1 / 9)) ∂ν) / d := by
        rw [← integral_div]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        unfold f
        ring
      _ = 0 := by rw [h₁, zero_div]

end HarmonicMap
