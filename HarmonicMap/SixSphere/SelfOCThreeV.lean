module

public import HarmonicMap.Defs.SelfOCThree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The Bernstein bounds for the odd quadratic

III.5E.1 of `main.tex`. In each difference the Bernstein
coefficients in (5E.1) are nonnegative on the full radius interval.
-/

public section

namespace HarmonicMap

private theorem block_0 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 2 * selfOCThreeV 0 r / 280 ≤ selfOCThreeCapV r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfOCThreeCapV r - (r ^ 2 * selfOCThreeV 0 r / 280) =
      ((1 - r) ^ 10 *
        (3491980247040000 * r ^ 2 * (1 - r) ^ 8 +
          12508129566720000 * r ^ 3 * (1 - r) ^ 7 +
          90423784884488000 * r ^ 4 * (1 - r) ^ 6 +
          265566553192028000 * r ^ 5 * (1 - r) ^ 5 +
          953958634878778875 * r ^ 6 * (1 - r) ^ 4 +
          2917696839976764250 * r ^ 7 * (1 - r) ^ 3 +
          9348405400084075910 * r ^ 8 * (1 - r) ^ 2 +
          14769122595401113920 * r ^ 9 * (1 - r) +
          25882337308394429646 * r ^ 10) +
      r ^ 10 *
        (27391061653150180060 * r * (1 - r) ^ 9 +
          27501469584009734108 * r ^ 2 * (1 - r) ^ 8 +
          20108646030138061344 * r ^ 3 * (1 - r) ^ 7 +
          11772300853839784795 * r ^ 4 * (1 - r) ^ 6 +
          5362586647210181506 * r ^ 5 * (1 - r) ^ 5 +
          1729358397270414870 * r ^ 6 * (1 - r) ^ 4 +
          421237995194354208 * r ^ 7 * (1 - r) ^ 3 +
          61979450781667244 * r ^ 8 * (1 - r) ^ 2 +
          5009141039346760 * r ^ 9 * (1 - r) +
          137582478336600 * r ^ 10)) /
        21504000000000 := by
    unfold selfOCThreeCapV
    norm_num [selfOCThreeV, selfOCThreeBlock]
    ring
  rw [he]
  positivity

private theorem block_1 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 2 * selfOCThreeV 1 r / 280 ≤ selfOCThreeCapV r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfOCThreeCapV r - (r ^ 2 * selfOCThreeV 1 r / 280) =
      ((1 - r) ^ 10 *
        (3456732364800000 * r ^ 2 * (1 - r) ^ 8 +
          11047278243840000 * r ^ 3 * (1 - r) ^ 7 +
          69929378357901000 * r ^ 4 * (1 - r) ^ 6 +
          108630076556280000 * r ^ 5 * (1 - r) ^ 5 +
          174339968091714925 * r ^ 6 * (1 - r) ^ 4 +
          179874045636653750 * r ^ 7 * (1 - r) ^ 3 +
          2210163229383681290 * r ^ 8 * (1 - r) ^ 2 +
          535388605648065280 * r ^ 9 * (1 - r) +
          3786850429251661314 * r ^ 10) +
      r ^ 10 *
        (435631577686401540 * r * (1 - r) ^ 9 +
          1586126180747416236 * r ^ 2 * (1 - r) ^ 8 +
          539148606379622208 * r ^ 3 * (1 - r) ^ 7 +
          280144252377886989 * r ^ 4 * (1 - r) ^ 6 +
          208443558319155790 * r ^ 5 * (1 - r) ^ 5 +
          15882504497209034 * r ^ 6 * (1 - r) ^ 4 +
          19314442428311072 * r ^ 7 * (1 - r) ^ 3 +
          1028950697719732 * r ^ 8 * (1 - r) ^ 2 +
          27177718162680 * r ^ 9 * (1 - r) +
          11134846501800 * r ^ 10)) /
        21504000000000 := by
    unfold selfOCThreeCapV
    norm_num [selfOCThreeV, selfOCThreeBlock]
    ring
  rw [he]
  positivity

private theorem block_2 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 2 * selfOCThreeV 2 r / 280 ≤ selfOCThreeCapV r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfOCThreeCapV r - (r ^ 2 * selfOCThreeV 2 r / 280) =
      ((1 - r) ^ 10 *
        (1927457996800000 * r ^ 2 * (1 - r) ^ 8 +
          10258055193600000 * r ^ 3 * (1 - r) ^ 7 +
          86912178549513125 * r ^ 4 * (1 - r) ^ 6 +
          400661164800286250 * r ^ 5 * (1 - r) ^ 5 +
          1659148973585649875 * r ^ 6 * (1 - r) ^ 4 +
          5260410596850956000 * r ^ 7 * (1 - r) ^ 3 +
          13915009541208433150 * r ^ 8 * (1 - r) ^ 2 +
          24777196376163677300 * r ^ 9 * (1 - r) +
          38692149508336033270 * r ^ 10) +
      r ^ 10 *
        (43983020572616367200 * r * (1 - r) ^ 9 +
          42192330152706768693 * r ^ 2 * (1 - r) ^ 8 +
          31392654845529450794 * r ^ 3 * (1 - r) ^ 7 +
          18627620682206277323 * r ^ 4 * (1 - r) ^ 6 +
          8680371312066502112 * r ^ 5 * (1 - r) ^ 5 +
          3054005098392965288 * r ^ 6 * (1 - r) ^ 4 +
          811612537619386360 * r ^ 7 * (1 - r) ^ 3 +
          148542687701668172 * r ^ 8 * (1 - r) ^ 2 +
          17203920059747680 * r ^ 9 * (1 - r) +
          956796215864800 * r ^ 10)) /
        10752000000000 := by
    unfold selfOCThreeCapV
    norm_num [selfOCThreeV, selfOCThreeBlock]
    ring
  rw [he]
  positivity

private theorem block_3 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 2 * selfOCThreeV 3 r / 280 ≤ selfOCThreeCapV r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfOCThreeCapV r - (r ^ 2 * selfOCThreeV 3 r / 280) =
      ((1 - r) ^ 10 *
        (390624378880000 * r ^ 2 * (1 - r) ^ 8 +
          2023831818240000 * r ^ 3 * (1 - r) ^ 7 +
          16202980204744125 * r ^ 4 * (1 - r) ^ 6 +
          69520965152304750 * r ^ 5 * (1 - r) ^ 5 +
          279620489973106625 * r ^ 6 * (1 - r) ^ 4 +
          884866736394232000 * r ^ 7 * (1 - r) ^ 3 +
          2411530899561488670 * r ^ 8 * (1 - r) ^ 2 +
          4376053734150578540 * r ^ 9 * (1 - r) +
          7134780501570469282 * r ^ 10) +
      r ^ 10 *
        (8479957567075351520 * r * (1 - r) ^ 9 +
          8606921658673340669 * r ^ 2 * (1 - r) ^ 8 +
          6833109900657833662 * r ^ 3 * (1 - r) ^ 7 +
          4361523868913765513 * r ^ 4 * (1 - r) ^ 6 +
          2201148373279645344 * r ^ 5 * (1 - r) ^ 5 +
          847296836168353128 * r ^ 6 * (1 - r) ^ 4 +
          246308820225391336 * r ^ 7 * (1 - r) ^ 3 +
          49701893914195540 * r ^ 8 * (1 - r) ^ 2 +
          6318021199486400 * r ^ 9 * (1 - r) +
          380935794720000 * r ^ 10)) /
        2150400000000 := by
    unfold selfOCThreeCapV
    norm_num [selfOCThreeV, selfOCThreeBlock]
    ring
  rw [he]
  positivity

/-- The second coefficient bound holds for all four transverse orders. -/
theorem self_oc_three_v (p : ℕ) (hp : p ≤ 3) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 2 * selfOCThreeV p r / 280 ≤ selfOCThreeCapV r := by
  interval_cases p
  · exact block_0 hr hr'
  · exact block_1 hr hr'
  · exact block_2 hr hr'
  · exact block_3 hr hr'

end HarmonicMap
