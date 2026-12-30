module

public import HarmonicMap.Sphere.Measure
import Mathlib.Tactic.Ring

/-!
# Matched products of the two radial parities

III.4B.4, `main.tex` lines 14309–14323. A pair of opposite
latitudes gives the signed difference of two squared norms.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Integrated inner product of the even and odd height parts. -/
theorem self_delta_product {f g : 𝕋 → 𝔽} (hf : Continuous f) (hg : Continuous g) :
    let E := fun η => (1 / 2 : ℝ) • (f η + g η)
    let O := fun η => (1 / 2 : ℝ) • (f η - g η)
    (∫ η, ⟪E η, O η⟫ ∂σ) = ((∫ η, ‖f η‖ ^ 2 ∂σ) - (∫ η, ‖g η‖ ^ 2 ∂σ)) / 4 := by
  intro E O
  have h (η) : ⟪E η, O η⟫ = (‖f η‖ ^ 2 - ‖g η‖ ^ 2) / 4 := by
    unfold E O
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_comm (g η) (f η), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  have i (u : 𝕋 → 𝔽) (hu : Continuous u) : Integrable (fun η => ‖u η‖ ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (hu.norm.pow 2)
  simp only [h, integral_div, integral_sub (i f hf) (i g hg)]

end HarmonicMap
