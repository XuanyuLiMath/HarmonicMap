module

public import HarmonicMap.Defs.SelfOCBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Convert

/-!
# The even radial blocks in the second direction

III.5G.2 of `main.tex`. The differences are positive sums in the
degree-thirteen Bernstein basis. Order four is the tangential complement.
-/

public section

namespace HarmonicMap

private theorem oc_even_v_0 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * selfOCBlockV true 0 r ≤ 60000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockV, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (576000000000000 * (1 - r) ^ 13 +
        7198912225280000 * r * (1 - r) ^ 12 +
        41437278639360000 * r ^ 2 * (1 - r) ^ 11 +
        145198774946006000 * r ^ 3 * (1 - r) ^ 10 +
        345033138983335000 * r ^ 4 * (1 - r) ^ 9 +
        586427332220545875 * r ^ 5 * (1 - r) ^ 8 +
        732867478121907000 * r ^ 6 * (1 - r) ^ 7 +
        681722525497844870 * r ^ 7 * (1 - r) ^ 6 +
        472169640523568220 * r ^ 8 * (1 - r) ^ 5 +
        240540689837336327 * r ^ 9 * (1 - r) ^ 4 +
        87428772006034508 * r ^ 10 * (1 - r) ^ 3 +
        21250479113713008 * r ^ 11 * (1 - r) ^ 2 +
        2989043119358920 * r ^ 12 * (1 - r) +
        162637204126700 * r ^ 13) /
        9600000000 by positivity) using 1
  ring

private theorem oc_even_v_1 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * selfOCBlockV true 1 r ≤ 60000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockV, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (1728000000000000 * (1 - r) ^ 13 +
        21569327800320000 * r * (1 - r) ^ 12 +
        123630747075840000 * r ^ 2 * (1 - r) ^ 11 +
        429405382972507750 * r ^ 3 * (1 - r) ^ 10 +
        1004964619243915000 * r ^ 4 * (1 - r) ^ 9 +
        1667942842503567875 * r ^ 5 * (1 - r) ^ 8 +
        2013147383154013000 * r ^ 6 * (1 - r) ^ 7 +
        1783857173566830780 * r ^ 7 * (1 - r) ^ 6 +
        1158006456184393180 * r ^ 8 * (1 - r) ^ 5 +
        543486156353617163 * r ^ 9 * (1 - r) ^ 4 +
        179253018095383452 * r ^ 10 * (1 - r) ^ 3 +
        39127320335674952 * r ^ 11 * (1 - r) ^ 2 +
        4864002528581480 * r ^ 12 * (1 - r) +
        206021537302300 * r ^ 13) /
        28800000000 by positivity) using 1
  ring

private theorem oc_even_v_2 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * selfOCBlockV true 2 r ≤ 60000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockV, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (864000000000000 * (1 - r) ^ 13 +
        10820730347520000 * r * (1 - r) ^ 12 +
        62313632874240000 * r ^ 2 * (1 - r) ^ 11 +
        217790453936194625 * r ^ 3 * (1 - r) ^ 10 +
        513794661782390000 * r ^ 4 * (1 - r) ^ 9 +
        861138589824222250 * r ^ 5 * (1 - r) ^ 8 +
        1051297147389113000 * r ^ 6 * (1 - r) ^ 7 +
        943040484367703205 * r ^ 7 * (1 - r) ^ 6 +
        618976254345791480 * r ^ 8 * (1 - r) ^ 5 +
        292074762136521568 * r ^ 9 * (1 - r) ^ 4 +
        95517175703739072 * r ^ 10 * (1 - r) ^ 3 +
        20128631902745572 * r ^ 11 * (1 - r) ^ 2 +
        2314492461645280 * r ^ 12 * (1 - r) +
        83711736102800 * r ^ 13) /
        14400000000 by positivity) using 1
  ring

private theorem oc_even_v_3 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * selfOCBlockV true 3 r ≤ 60000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockV, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (9600000000000 * (1 - r) ^ 13 +
        120572579840000 * r * (1 - r) ^ 12 +
        697781033280000 * r ^ 2 * (1 - r) ^ 11 +
        2462336523585500 * r ^ 3 * (1 - r) ^ 10 +
        5905158425931250 * r ^ 4 * (1 - r) ^ 9 +
        10147469238754125 * r ^ 5 * (1 - r) ^ 8 +
        12827578093452000 * r ^ 6 * (1 - r) ^ 7 +
        12045603510818810 * r ^ 7 * (1 - r) ^ 6 +
        8374976696018610 * r ^ 8 * (1 - r) ^ 5 +
        4240710001171901 * r ^ 9 * (1 - r) ^ 4 +
        1511759242730204 * r ^ 10 * (1 - r) ^ 3 +
        356258878099704 * r ^ 11 * (1 - r) ^ 2 +
        48943867858960 * r ^ 12 * (1 - r) +
        2846625742100 * r ^ 13) /
        160000000 by positivity) using 1
  ring

private theorem oc_even_v_4 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * selfOCBlockV true 4 r ≤ 60000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockV, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (38400000000000 * (1 - r) ^ 13 +
        481562050560000 * r * (1 - r) ^ 12 +
        2774755307520000 * r ^ 2 * (1 - r) ^ 11 +
        9727920830691375 * r ^ 3 * (1 - r) ^ 10 +
        23164761321600000 * r ^ 4 * (1 - r) ^ 9 +
        39611959088240250 * r ^ 5 * (1 - r) ^ 8 +
        50154657487443000 * r ^ 6 * (1 - r) ^ 7 +
        47789816005884915 * r ^ 7 * (1 - r) ^ 6 +
        34475683325511240 * r ^ 8 * (1 - r) ^ 5 +
        18754623497906484 * r ^ 9 * (1 - r) ^ 4 +
        7551849597384336 * r ^ 10 * (1 - r) ^ 3 +
        2148963746959836 * r ^ 11 * (1 - r) ^ 2 +
        388015031480640 * r ^ 12 * (1 - r) +
        33276839366400 * r ^ 13) /
        640000000 by positivity) using 1
  ring

/-- The even bound for the second direction, uniformly in the transverse order. -/
theorem self_oc_even_v {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℕ) (hp : p ≤ 4) :
    r * selfOCBlockV true p r ≤ 60000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  interval_cases p
  · exact oc_even_v_0 hr hr'
  · exact oc_even_v_1 hr hr'
  · exact oc_even_v_2 hr hr'
  · exact oc_even_v_3 hr hr'
  · exact oc_even_v_4 hr hr'

end HarmonicMap
