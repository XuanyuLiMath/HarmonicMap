module

public import HarmonicMap.SixSphere.SelfZonalRow
public import HarmonicMap.SixSphere.SelfZonalMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The first derivative and potential entries in (EV5)

III.6B.2 of `main.tex`. The difference of the two transformed
squares gives both mixed terms. The low part of the weighted
mass is expressed in the normalization of (ER).
-/

public section

namespace HarmonicMap

/-- Stated once for its uses here and in `SelfFEDelta`. -/
theorem self_lk_product :
    selfZonalA 4 * selfZonalD 4 = selfZonalC 2 * selfZonalC 3 := by
  apply (sq_eq_sq₀ (by unfold selfZonalA selfZonalD; positivity)
    (mul_nonneg (self_zonal_c_pos _).le (self_zonal_c_pos _).le)).mp
  norm_num [mul_pow, self_zonal_a_sq, self_zonal_d_sq, self_zonal_c_sq]

private theorem lk_diff (n x : ℝ) :
    (selfZonalA 4 * x - selfZonalD 4 * n) ^ 2 - (selfZonalA 4 * x) ^ 2 =
    4 / 33 * n ^ 2 - 2 * (selfZonalC 2 * selfZonalC 3) * n * x := by
  have h : selfZonalD 4 ^ 2 = 4 / 33 := by norm_num [self_zonal_d_sq]
  rw [← h, ← self_lk_product]
  ring

/-- Recover the low entries and both mixed terms from the first transformed square. -/
theorem self_lk_mix {m n b x M S X D F U : ℝ}
    (hc : Real.sqrt (4 / 147) * n = b / 14) (hn : n ^ 2 = 3 / 16 * b ^ 2)
    (hf : F = m ^ 2 + n ^ 2 + M) (hu : F - X = U)
    (hs : U - (6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2) =
      S + (selfZonalA 4 * x - selfZonalD 4 * n) ^ 2 - (selfZonalA 4 * x) ^ 2)
    (hd : 8 * (F - m ^ 2) + 18 * (U - (6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2)) ≤ D) :
    X = m ^ 2 / 7 + 2 * Real.sqrt (4 / 147) * m * n + selfZonalM 2 * n ^ 2 +
      2 * n * (selfZonalC 2 * selfZonalC 3 * x) + M - S ∧
    selfZonalT 2 * n ^ 2 - 2 * selfZonalU 2 * n * x + 8 * M + 18 * S ≤ D := by
  obtain ⟨hm, ht, -⟩ := self_zonal_table
  rw [hm, ht, selfZonalU, show (2 : ℕ) + 1 = 3 by rfl]
  push_cast
  rw [add_sub_assoc, lk_diff] at hs
  constructor
  · linarith only [hs, hf, hu, hn, congrArg (m * ·) hc]
  · linarith only [hd, hs, hf]

end HarmonicMap
