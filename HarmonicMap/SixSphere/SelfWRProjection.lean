module

public import HarmonicMap.Defs.SelfWR
public import HarmonicMap.SixSphere.SelfZonalSecond
import HarmonicMap.SixSphere.SelfZonalRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second-degree derivative projection

III.4A.2, `main.tex` lines 13710–13718. The degree-two
term of (2D.5) is the required positive square.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Project the derivative with one extra factor of squared radius. -/
theorem self_wr_projection (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := selfZonalCoeff ν f
    1.14 / 14 * (112 / 11 * F 2 - 18 * selfWRC 2 * F 4) ^ 2 ≤
      1.14 * (∫ t, (1 - t ^ 2) * D t ^ 2 ∂ν) := by
  intro ν F
  have h := le_hasSum (self_zonal_second a ha hf hD hd) 1 (fun j _ => by positivity)
  have he : selfZonalRow F 2 = 112 / 11 * F 2 - 18 * selfWRC 2 * F 4 := by
    rw [selfZonalRow, self_zonal_table.2.1]
    have hu : selfZonalU 2 = 18 * selfWRC 2 := by
      unfold selfZonalU selfWRC
      push_cast
      ring
    rw [hu]
    norm_num [show selfZonalU 0 = 0 by norm_num [selfZonalU]]
  change selfZonalRow F 2 ^ 2 / ((((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 6)) ≤ _ at h
  rw [he] at h
  norm_num at h
  linarith only [h]

end HarmonicMap
