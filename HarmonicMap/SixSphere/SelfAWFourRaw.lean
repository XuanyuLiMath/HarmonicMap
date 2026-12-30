module

public import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.Ring

/-!
# Centering the mixed terms

III.4C.2, (4C.4) of `main.tex`. Separate the angular mean
from the two raw angular integrals in (AE) and (W7).
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem aw_four_product {g y D : 𝕋 → ℝ} (hg : Continuous g) (hy : Continuous y)
    (hD : Continuous D) (r A B : ℝ) :
    (∫ η, r * (A * g η * y η + B * D η) ∂σ) =
      r * (A * (∫ η, g η * y η ∂σ) + B * (∫ η, D η ∂σ)) := by
  have hi : Integrable (fun η => g η * y η) σ := integrable_sphere_of_continuous 5 _ (hg.mul hy)
  have hj := integrable_sphere_of_continuous 5 _ hD
  simp only [mul_assoc A]
  rw [integral_const_mul, integral_add (hi.const_mul _) (hj.const_mul _),
    integral_const_mul, integral_const_mul]

/-- The pairing on angular constants and the remaining centered expression. -/
theorem self_aw_four_raw {g y D : 𝕋 → ℝ} (hg : Continuous g) (hy : Continuous y)
    (hD : Continuous D) (r A N K U W α z : ℝ) :
    let c := A - α * z * U
    let d := -4 * N * K - α * z * W
    let M := (∫ η, g η ∂σ) * (∫ η, y η ∂σ)
    2 * (∫ η, r * (A * g η * y η - 4 * N * K * D η) ∂σ) -
      2 * α * (∫ η, r * z * (U * g η * y η + W * D η) ∂σ) =
    2 * r * (c * M + (c * ((∫ η, g η * y η ∂σ) - M) + d * (∫ η, D η ∂σ))) := by
  intro c d M
  have he (η) : A * g η * y η - 4 * N * K * D η =
      A * g η * y η + (-4 * N * K) * D η := by rw [neg_mul, neg_mul, neg_mul, sub_eq_add_neg]
  simp only [he]
  rw [aw_four_product hg hy hD, aw_four_product hg hy hD]
  unfold c d
  ring

end HarmonicMap
