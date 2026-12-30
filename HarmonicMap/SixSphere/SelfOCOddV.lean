module

public import HarmonicMap.Defs.SelfOCBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Convert

/-!
# The odd radial blocks in the second direction

III.5D.2 of `main.tex`. The differences are positive sums in the
degree-thirteen Bernstein basis. Order four is the tangential complement.
-/

public section

namespace HarmonicMap

private theorem oc_odd_v_0 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCBlockV false 0 r ≤ 66000 := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockV, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (9145487360000 * (1 - r) ^ 13 +
        115602978080000 * r * (1 - r) ^ 12 +
        664510578755750 * r ^ 2 * (1 - r) ^ 11 +
        2304174506155125 * r ^ 3 * (1 - r) ^ 10 +
        5386173675904000 * r ^ 4 * (1 - r) ^ 9 +
        8977556809672125 * r ^ 5 * (1 - r) ^ 8 +
        10993361147695490 * r ^ 6 * (1 - r) ^ 7 +
        10024306750786055 * r ^ 7 * (1 - r) ^ 6 +
        6805506951210044 * r ^ 8 * (1 - r) ^ 5 +
        3386874281674795 * r ^ 9 * (1 - r) ^ 4 +
        1189253057327132 * r ^ 10 * (1 - r) ^ 3 +
        272008010957656 * r ^ 11 * (1 - r) ^ 2 +
        33896177154240 * r ^ 12 * (1 - r) +
        1323738080900 * r ^ 13) /
        160000000 by positivity) using 1
  ring

private theorem oc_odd_v_1 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCBlockV false 1 r ≤ 66000 := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockV, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (1770762240000 * (1 - r) ^ 13 +
        21971602080000 * r * (1 - r) ^ 12 +
        123279027610500 * r ^ 2 * (1 - r) ^ 11 +
        414550353378375 * r ^ 3 * (1 - r) ^ 10 +
        932577536976625 * r ^ 4 * (1 - r) ^ 9 +
        1482550494516450 * r ^ 5 * (1 - r) ^ 8 +
        1714159667958410 * r ^ 6 * (1 - r) ^ 7 +
        1460400190568495 * r ^ 7 * (1 - r) ^ 6 +
        917309239277561 * r ^ 8 * (1 - r) ^ 5 +
        419023560356180 * r ^ 9 * (1 - r) ^ 4 +
        134048423514408 * r ^ 10 * (1 - r) ^ 3 +
        27398288469464 * r ^ 11 * (1 - r) ^ 2 +
        2762487126060 * r ^ 12 * (1 - r) +
        12655334600 * r ^ 13) /
        32000000 by positivity) using 1
  ring

private theorem oc_odd_v_2 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCBlockV false 2 r ≤ 66000 := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockV, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (36181770240000 * (1 - r) ^ 13 +
        452326638720000 * r * (1 - r) ^ 12 +
        2565334344304875 * r ^ 2 * (1 - r) ^ 11 +
        8753333711502375 * r ^ 3 * (1 - r) ^ 10 +
        20071167443673500 * r ^ 4 * (1 - r) ^ 9 +
        32683796241651000 * r ^ 5 * (1 - r) ^ 8 +
        38899347356201035 * r ^ 6 * (1 - r) ^ 7 +
        34249483471381495 * r ^ 7 * (1 - r) ^ 6 +
        22267242217588246 * r ^ 8 * (1 - r) ^ 5 +
        10501010502275530 * r ^ 9 * (1 - r) ^ 4 +
        3442400591183988 * r ^ 10 * (1 - r) ^ 3 +
        715328393659804 * r ^ 11 * (1 - r) ^ 2 +
        74834175299160 * r ^ 12 * (1 - r) +
        1228939300600 * r ^ 13) /
        640000000 by positivity) using 1
  ring

private theorem oc_odd_v_3 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCBlockV false 3 r ≤ 66000 := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockV, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (10020515840000 * (1 - r) ^ 13 +
        131807885120000 * r * (1 - r) ^ 12 +
        796496948865500 * r ^ 2 * (1 - r) ^ 11 +
        2922882885516750 * r ^ 3 * (1 - r) ^ 10 +
        7253631504685375 * r ^ 4 * (1 - r) ^ 9 +
        12827703140206125 * r ^ 5 * (1 - r) ^ 8 +
        16589168036270810 * r ^ 6 * (1 - r) ^ 7 +
        15834368558837420 * r ^ 7 * (1 - r) ^ 6 +
        11107713705190511 * r ^ 8 * (1 - r) ^ 5 +
        5620623803902105 * r ^ 9 * (1 - r) ^ 4 +
        1973993672829908 * r ^ 10 * (1 - r) ^ 3 +
        447304025958664 * r ^ 11 * (1 - r) ^ 2 +
        56320733601060 * r ^ 12 * (1 - r) +
        2654817742100 * r ^ 13) /
        160000000 by positivity) using 1
  ring

private theorem oc_odd_v_4 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCBlockV false 4 r ≤ 66000 := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockV, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (40730050560000 * (1 - r) ^ 13 +
        520701358080000 * r * (1 - r) ^ 12 +
        3061652138211375 * r ^ 2 * (1 - r) ^ 11 +
        10970122152291375 * r ^ 3 * (1 - r) ^ 10 +
        26746000409840250 * r ^ 4 * (1 - r) ^ 9 +
        46909912575683250 * r ^ 5 * (1 - r) ^ 8 +
        60992921493327915 * r ^ 6 * (1 - r) ^ 7 +
        59658651331396155 * r ^ 7 * (1 - r) ^ 6 +
        44021986823417724 * r ^ 8 * (1 - r) ^ 5 +
        24278953095290820 * r ^ 9 * (1 - r) ^ 4 +
        9755341344344172 * r ^ 10 * (1 - r) ^ 3 +
        2708242778440476 * r ^ 11 * (1 - r) ^ 2 +
        465067870847040 * r ^ 12 * (1 - r) +
        37116839366400 * r ^ 13) /
        640000000 by positivity) using 1
  ring

/-- The odd bound for the second direction, uniformly in the transverse order. -/
theorem self_oc_odd_v {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℕ) (hp : p ≤ 4) :
    selfOCBlockV false p r ≤ 66000 := by
  interval_cases p
  · exact oc_odd_v_0 hr hr'
  · exact oc_odd_v_1 hr hr'
  · exact oc_odd_v_2 hr hr'
  · exact oc_odd_v_3 hr hr'
  · exact oc_odd_v_4 hr hr'

end HarmonicMap
