module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cleared comparison in (W4b)

III.4B.5, `main.tex` lines 14421–14440. Use two intervals in
the squared height. Each displayed row has its binomial factors
and the inverse fourth power of the interval length included.
-/

public section

namespace HarmonicMap

private theorem wr_four_left (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 0.7)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    let l := y / 10
    let s := 1 - x
    let ρ := 1 - 1.63 * l
    let d := 2.7 - 1.6 * x + 3.1 * x ^ 2
    let P := 88 + 62 * x + 286 * x ^ 2
    let T := 65 + 23 * x + 87 * x ^ 2
    0 ≤ (10 - ρ * d) * (108 - 845 * l * s * x) -
      ρ * (8 * s * T + 13.5 * l * x * P + 29.062 * l * s * x * (0.7 * P + 1.429 * T)) := by
  intro l s ρ d P T
  let u := 0.7 - x
  let v := x
  have hu : 0 ≤ u := sub_nonneg.mpr hx'
  have hv : 0 ≤ v := hx
  have hw : 0 ≤ 1 - y := sub_nonneg.mpr hy'
  let c0 := 2684000 / 2401 * u ^ 4 + 14297600 / 2401 * u ^ 3 * v +
      22639480 / 2401 * u ^ 2 * v ^ 2 + 15509440 / 2401 * u * v ^ 3 +
      4483560 / 2401 * v ^ 4
  let c1 := 955844 / 343 * u ^ 4 + 3573427293 / 343000 * u ^ 3 * v +
      13543764891 / 1071875 * u ^ 2 * v ^ 2 + 36597904527 / 6125000 * u * v ^ 3 +
      2833527450519 / 1715000000 * v ^ 4
  let c2 := 4006908 / 2401 * u ^ 4 + 11103890975287 / 2401000000 * u ^ 3 * v +
      14119615241747 / 3751562500 * u ^ 2 * v ^ 2 +
      93454349445851 / 300125000000 * u * v ^ 3 +
      884930104390821 / 12005000000000 * v ^ 4
  have h : 0 ≤ c0 * (1 - y) ^ 2 + c1 * y * (1 - y) + c2 * y ^ 2 := by
    unfold c0 c1 c2
    positivity
  refine h.trans_eq ?_
  unfold c0 c1 c2 u v ρ l d T P s
  ring

private theorem wr_four_right (x y : ℝ) (hx : 0.7 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    let l := y / 10
    let s := 1 - x
    let ρ := 1 - 1.63 * l
    let d := 2.7 - 1.6 * x + 3.1 * x ^ 2
    let P := 88 + 62 * x + 286 * x ^ 2
    let T := 65 + 23 * x + 87 * x ^ 2
    0 ≤ (10 - ρ * d) * (108 - 845 * l * s * x) -
      ρ * (8 * s * T + 13.5 * l * x * P + 29.062 * l * s * x * (0.7 * P + 1.429 * T)) := by
  intro l s ρ d P T
  let u := 1 - x
  let v := x - 0.7
  have hu : 0 ≤ u := sub_nonneg.mpr hx'
  have hv : 0 ≤ v := sub_nonneg.mpr hx
  have hw : 0 ≤ 1 - y := sub_nonneg.mpr hy'
  let c0 := 1494520 / 27 * u ^ 4 + 234240 * u ^ 3 * v + 3396920 / 9 * u ^ 2 * v ^ 2 +
      7448800 / 27 * u * v ^ 3 + 232000 / 3 * v ^ 4
  let c1 := 2203854683737 / 45000000 * u ^ 4 + 19120106069 / 93750 * u ^ 3 * v +
      8579184221 / 25000 * u ^ 2 * v ^ 2 + 501553693 / 1800 * u * v ^ 3 + 91128 * v ^ 4
  let c2 := 294976701463607 / 135000000000 * u ^ 4 + 2399075619259 / 281250000 * u ^ 3 * v +
      757328449977 / 25000000 * u ^ 2 * v ^ 2 + 264693369683 / 5400000 * u * v ^ 3 +
      76918 / 3 * v ^ 4
  have h : 0 ≤ c0 * (1 - y) ^ 2 + c1 * y * (1 - y) + c2 * y ^ 2 := by
    unfold c0 c1 c2
    positivity
  refine h.trans_eq ?_
  unfold c0 c1 c2 u v ρ l d T P s
  ring

/-- The comparison after multiplying by the two positive denominators. -/
theorem self_wr_four_bernstein (x l : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) :
    let s := 1 - x
    let ρ := 1 - 1.63 * l
    let d := 2.7 - 1.6 * x + 3.1 * x ^ 2
    let P := 88 + 62 * x + 286 * x ^ 2
    let T := 65 + 23 * x + 87 * x ^ 2
    0 ≤ (10 - ρ * d) * (108 - 845 * l * s * x) -
      ρ * (8 * s * T + 13.5 * l * x * P + 29.062 * l * s * x * (0.7 * P + 1.429 * T)) := by
  have hy : 0 ≤ 10 * l := by positivity
  have hy' : 10 * l ≤ 1 := by linarith only [hl']
  have he : 10 * l / 10 = l := by ring
  rcases le_total x 0.7 with h | h
  · simpa only [he] using wr_four_left x (10 * l) hx h hy hy'
  · simpa only [he] using wr_four_right x (10 * l) h hx' hy hy'

end HarmonicMap
