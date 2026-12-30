module

public import HarmonicMap.SixSphere.SelfFEFactors
public import HarmonicMap.SixSphere.SelfZonalRow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The first two derivative squares in the strong average

III.5C.1 of `main.tex`. Retain the second square. For the first square
keep the exact signed mixed term and round down only the last coefficient.
-/

public section

namespace HarmonicMap

private theorem fe_first (b y : ℝ) :
    let β := Real.sqrt 3 / 4 * selfZonalC 2 * selfZonalC 3
    3 / 16 * 1.14 * (112 / 11) ^ 2 / 14 * b ^ 2 -
      2 * (1.14 * 18 * (112 / 11) / 14) * β * b * y + 1.25 * y ^ 2 ≤
      1.14 * ((selfZonalT 2 * (Real.sqrt 3 / 4 * b) - selfZonalU 2 * y) ^ 2 / 14) := by
  intro β
  have hu : selfZonalU 2 ^ 2 = 18 ^ 2 * (224 / 4719) := by
    have he : selfZonalU 2 = 18 * (selfZonalC 2 * selfZonalC 3) := by
      unfold selfZonalU
      norm_num only [Nat.cast_ofNat, Nat.reduceAdd]
      ring
    rw [he, mul_pow, mul_pow, self_zonal_table.2.2.2.1]
  have hc : Real.sqrt 3 / 4 * selfZonalU 2 = 18 * β := by
    unfold selfZonalU β
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd]
    ring
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [self_zonal_table.2.1, sub_sq, mul_pow (112 / 11 : ℝ), mul_pow (Real.sqrt 3 / 4),
    div_pow (Real.sqrt 3), hr, mul_pow (selfZonalU 2), hu]
  linarith only [congrArg (fun q => q * b * y) hc, sq_nonneg y]

/-- Both squares of (2D.5) in the rescaled coordinates of (5C.2). -/
theorem self_fe_numeric (b y z : ℝ) :
    let β := Real.sqrt 3 / 4 * selfZonalC 2 * selfZonalC 3
    let γ := selfZonalC 4 * selfZonalC 5
    3 / 16 * 1.14 * (112 / 11) ^ 2 / 14 * b ^ 2 -
      2 * (1.14 * 18 * (112 / 11) / 14) * β * b * y + 1.25 * y ^ 2 +
      1.14 * (40 / 11 * y - 3 * β * b - 22 / 3 * γ * z) ^ 2 ≤
      1.14 * (
        (selfZonalT 2 * (Real.sqrt 3 / 4 * b) - selfZonalU 2 * y) ^ 2 / 14 +
        (40 / 11 * y - selfZonalU 2 / 6 * (Real.sqrt 3 / 4 * b) - selfZonalU 4 / 6 * z) ^ 2) := by
  intro β γ
  obtain ⟨_, _, h₂, h₆, _⟩ := self_fe_factors
  have h : selfZonalU 2 / 6 * (Real.sqrt 3 / 4 * b) = 3 * β * b := by
    rw [← show selfZonalU 2 * Real.sqrt 3 / 24 = 3 * β from h₂]
    ring
  rw [h, show selfZonalU 4 / 6 = 22 / 3 * γ from h₆, mul_add (1.14 : ℝ)]
  exact add_le_add (fe_first b y) le_rfl

end HarmonicMap
