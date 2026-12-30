module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining the symmetric source estimates

III.7D.3 of `main.tex`. Insert the projection estimate (FI9) and
combine the centered and parallel terms in (FI24).
-/

public section

namespace HarmonicMap

/-- The cost after expanding the square about the corrected cubic coefficient. -/
theorem self_oe_cost {t g Q C D T P B A R H s : ℝ} (ht : 0 < t) (hQ : 0 < Q)
    (hT : T ≤ g / 24 * B) (hD : t * (D - C) ≤ s * H) :
    let w := t / (4 * Q)
    let ρ := g / (24 * t)
    w * (ρ * B + 2 * P) ≤ w * A + R →
      (t ^ 2 * D + 2 * t * P + T) / (4 * Q) ≤ w * t * C + w * A + w * s * H + R := by
  intro w ρ h
  have hw : 0 ≤ w := by unfold w; positivity
  calc
    _ ≤ (t ^ 2 * D + 2 * t * P + g / 24 * B) / (4 * Q) :=
      div_le_div_of_nonneg_right (add_le_add le_rfl hT) (by positivity)
    _ = w * t * D + w * (ρ * B + 2 * P) := by
      unfold w ρ
      field_simp
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hD hw, h]

end HarmonicMap
