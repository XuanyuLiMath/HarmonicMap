module

public import HarmonicMap.SixSphere.SpreadBasic
import HarmonicMap.SixSphere.LastScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The square cost of the stress variation

III.1.16, `main.tex` lines 8190–8200. Use the reciprocal majorant
from II.D with its tangent point chosen from the actual spread.
-/

public section

namespace HarmonicMap

/-- In both stress rows, interpolation at the lower bound `l` and
at `1 + d / (1 - l)` controls the entire square cost. -/
theorem self_stress_square {x : Fin 7 → ℝ} {l : ℝ} (hl : 0 < l) (hl' : l < 1)
    (hx : ∀ i, l ≤ x i) (hs : ∑ i, x i = 7) (τ : ℝ) :
    let d := spread x
    (∑ i, x i * (τ * (1 / x i - 1)) ^ 2) ≤ 7 * τ ^ 2 * d / (l * (1 + d / (1 - l))) := by
  intro d
  let b := 1 + d / (1 - l)
  have hgap := sub_pos.mpr hl'
  have hd : 0 ≤ d := spread_nonneg x
  have hb : 0 < b := by unfold b; positivity
  have he : (1 - l) * (1 - b) ^ 2 + d = d * b := by
    unfold b
    field_simp
    ring
  refine correctionMass_le_of (τ := τ) (y := b) (κ := 1 / (l * b ^ 2))
    hx hl (by positivity) ?_ hs (le_refl d) ?_
  · rw [mul_assoc, one_div, inv_mul_cancel₀ (by positivity)]
  · apply le_of_eq
    change τ ^ 2 * (7 * (1 / (l * b ^ 2) * (1 - l) * (1 - b) ^ 2) +
      7 * (1 / (l * b ^ 2)) * d) = 7 * τ ^ 2 * d / (l * b)
    rw [mul_assoc (1 / (l * b ^ 2)), ← mul_assoc 7, ← mul_add, he]
    field_simp

end HarmonicMap
