module

public import HarmonicMap.Defs.SelfWRWeight
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radial potential in (AK1)

III.5A.2 of `main.tex`. With the exact coefficient from (W7), the
difference of the two potentials has a positive Bernstein expansion
of degree eight on the unit interval.
-/

public section

namespace HarmonicMap

/-- The potential after completing the radial derivative square dominates the (AK1) weight. -/
theorem self_ak_potential {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let x := 1 - s
    let B := selfWRBc + 1.14 * s
    let ν := 0.8875 - 0.30 * (1 - r) ^ 2
    let L := selfWRBc * (ν * (6 - ν) + (8 - ν) * (1 - ν) * s) +
      1.14 * s * (ν * (8 - ν) + (10 - ν) * (1 - ν) * s)
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let D := r * (39.6812 - 9.8865 * x)
    let V := -6 * lam - D + 0.75 * (30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3)
    let φ := 0.2374 - 3.033 * (1 - r) + (1 - r) ^ 2 *
      (6.065 - 8.278 * r + 12.897 * r ^ 2 + 0.473 * r ^ 3 + 3.733 * r ^ 4)
    10.2 * r + φ ≤ L + B * r * x * (0.60 * (1 - r)) + V := by
  intro s x B ν L k lam D V φ
  let w := 1 - r
  have hw : 0 ≤ w := sub_nonneg.mpr hr'
  have h : L + B * r * x * (0.60 * (1 - r)) + V - (10.2 * r + φ) =
      (293609763 * w ^ 8 + 1184074488 * r * w ^ 7 + 3133255345 * r ^ 2 * w ^ 6 +
        3925950358 * r ^ 3 * w ^ 5 + 2030017781 * r ^ 4 * w ^ 4 + 81587340 * r ^ 5 * w ^ 3 +
        26847911 * r ^ 6 * w ^ 2 + 3455494 * r ^ 7 * w + 258480 * r ^ 8) / 2816000000 := by
    unfold L B ν V lam D k φ x s w selfWRBc
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

end HarmonicMap
