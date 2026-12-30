module

public import HarmonicMap.SixSphere.SelfXOWeak
import Mathlib.Tactic.Linarith

/-!
# Six signed pairings in the interaction of averages

III.4D.2 of `main.tex`. Insert the bounds for the four
unprojected terms and the two polynomial projections into
the two-row comparison.
-/

public section

namespace HarmonicMap

/-- The weak error terms with their signed coefficients. -/
theorem self_xo_pair_price {α R J X u v e η A B C D E F : ℝ}
    (ha : 0 ≤ α) (hl : α ^ 2 ≤ 0.10) (hr : 0 ≤ R) (hr' : R < 1 - 1.63 * α ^ 2)
    (hA : |A| ≤ e * 1 * u * J) (hB : |B| ≤ e * 0.20 * (X * J))
    (hC : |C| ≤ e * (0.369 * Real.sqrt R) * v * J) (hD : |D| ≤ η * 1 * v * J)
    (hE : |E| ≤ η * (0.369 * Real.sqrt R) * u * J)
    (hF : |F| ≤ η * (0.369 * Real.sqrt R) * 0.102 * (X * J)) :
    let ρ := 1 - 1.63 * α ^ 2
    let t := R / ρ
    let χ := 62.5 ^ 2 * J ^ 2 / (4 * 107.8 * (ρ - R))
    0 ≤ 62.5 * (α * (A + B) - C) + 62.5 * (α * D - (E + F)) +
      13.6 * (1 - t) * e ^ 2 + (7.324 - 2.17 * R) * η ^ 2 +
      2.2 * χ * u ^ 2 + 2.6 * χ * v ^ 2 + 0.30 * χ * X ^ 2 := by
  intro ρ t χ
  have h := self_xo_weak hl hr hr' J u v X e η
  dsimp only at h
  unfold χ t ρ
  linarith only [h, mul_le_mul_of_nonneg_left (abs_le.mp hA).1 ha,
    mul_le_mul_of_nonneg_left (abs_le.mp hB).1 ha, (abs_le.mp hC).2,
    mul_le_mul_of_nonneg_left (abs_le.mp hD).1 ha, (abs_le.mp hE).2, (abs_le.mp hF).2]

end HarmonicMap
