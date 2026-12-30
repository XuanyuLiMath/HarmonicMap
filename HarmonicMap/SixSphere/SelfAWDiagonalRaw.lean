module

public import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.LinearCombination

/-!
# Combining the three diagonal energies

III.4C.2 of `main.tex`. The full spherical derivative in (W7)
adds the same coefficient to the angular and axial derivatives
in (4C.2). Only nonpolar heights are needed here.
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The raw diagonal integrand and the two effective derivative weights. -/
theorem self_aw_diagonal_raw {D G H Y : 𝕋 → ℝ}
    (hD : Continuous D) (hG : Integrable G σ) (hY : Continuous Y)
    {s : ℝ} (hs : 0 < s) (he : ∀ η, G η = s * H η - D η ^ 2) (A B S V : ℝ) :
    (∫ η, B * D η ^ 2 + A * G η + S * H η + V * Y η ^ 2 ∂σ) =
      (B + S / s) * (∫ η, D η ^ 2 ∂σ) + (A + S / s) * (∫ η, G η ∂σ) +
        V * (∫ η, Y η ^ 2 ∂σ) := by
  have iD : Integrable (fun η => D η ^ 2) σ := integrable_sphere_of_continuous 5 _ (hD.pow 2)
  have iY : Integrable (fun η => Y η ^ 2) σ := integrable_sphere_of_continuous 5 _ (hY.pow 2)
  have i : Integrable (fun η => (B + S / s) * D η ^ 2 + (A + S / s) * G η) σ :=
    (iD.const_mul _).add (hG.const_mul _)
  rw [← integral_const_mul, ← integral_const_mul (A + S / s), ← integral_const_mul V,
    ← integral_add (iD.const_mul _) (hG.const_mul _), ← integral_add i (iY.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [he]
  have hv := div_mul_cancel₀ S hs.ne'
  linear_combination -H η * hv

end HarmonicMap
