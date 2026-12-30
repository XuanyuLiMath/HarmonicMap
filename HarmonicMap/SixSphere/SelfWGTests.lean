module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The thirteen pairs of polynomial tests in (WH17)

III.4G.2 of `main.tex`. Each row splits its two polynomials into a common
lower bound and a remainder with positive rational coefficients.
-/

public section

namespace HarmonicMap

private theorem wg_tests_cubic (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 7 - 9 * u - 2 * u ^ 2 + 49 * u ^ 3 := by
  linarith only [sq_nonneg (3 * u - 1), mul_nonneg hu (sq_nonneg (4 * u - 1)),
    sq_nonneg u, pow_nonneg hu 3]

private theorem wg_tests_early (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 18 + 80 * u + 5 * u ^ 2 - 70 * u ^ 3 + 57 * u ^ 4 := by
  have h := mul_nonneg (mul_nonneg hu (sq_nonneg (1 - u))) (show 0 ≤ 1 + 2 * u by positivity)
  linarith only [hu, sq_nonneg u, h, pow_nonneg hu 4]

private theorem wg_tests_late (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 11 - 6 * u + 100 * u ^ 2 + 6 * u ^ 3 := by
  linarith only [sq_nonneg (3 * u - 1), sq_nonneg u, pow_nonneg hu 3]

/-- Both tests in (WH17) for row 1. -/
theorem self_wg_tests_1 :
    selfWGSeventeen (22.875 + 0 - 5 - 13.79) (3.65 - 0) 8.5 2.85 3844
      (108 * (1 + 0.50) * 0.086) (108 * (1 + 0.50) * 0.083) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          6731 / 1600 + 4581571 / 1056000 * u +
          338211 / 8800 * u ^ 2 + 19861 / 110 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_early u hu) (show 0 ≤
          21223397 / 21248000 + 1114433887 / 1274880000 * u +
          161190029 / 637440000 * u ^ 2 + 3067863101 / 424960000 * u ^ 3 +
          46832967 / 5312000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 2. -/
theorem self_wg_tests_2 :
    selfWGSeventeen (22.875 + 0 - 5 - 14.12) (3.65 - 0) 9.5 3.15 3500
      (108 * (1 + 0.50) * 0.084) (108 * (1 + 0.50) * 0.076) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          3893 / 1600 + 15393467 / 1056000 * u +
          568043 / 4400 * u ^ 2 + 2611 / 11 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_early u hu) (show 0 ≤
          1294841 / 3891200 + 5087958269 / 233472000 * u +
          3785708443 / 116736000 * u ^ 2 + 5750049 / 20480000 * u ^ 3 +
          93363 / 256000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 3. -/
theorem self_wg_tests_3 :
    selfWGSeventeen (22.875 + 0 - 3.65 - 15.53) (3.65 - 0) 10.5 1.07 1850
      (108 * (1 + 0.60) * 0.083) (108 * (1 + 0.60) * 0.068) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          3377 / 1600 + 38807707 / 5280000 * u +
          116472953 / 1320000 * u ^ 2 + 65517 / 5500 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          9975482831 / 1392640000 + 28001535666311 / 417792000000 * u +
          13037310167 / 557056000 * u ^ 2 + 720921036247 / 16711680000 * u ^ 3 +
          975304679 / 69632000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 4. -/
theorem self_wg_tests_4 :
    selfWGSeventeen (22.875 + 0 - 3.65 - 15.80) (3.65 - 0) 11 1.07 1850
      (108 * (1 + 0.60) * 0.098) (108 * (1 + 0.60) * 0.066) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          211 / 320 + 70171 / 96000 * u +
          21101057 / 240000 * u ^ 2 + 12953 / 1000 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          365470213 / 112640000 + 1772067414253 / 33792000000 * u +
          41780714389 / 1126400000 * u ^ 2 + 5455845943 / 122880000 * u ^ 3 +
          5494343 / 512000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 5. -/
theorem self_wg_tests_5 :
    selfWGSeventeen (22.875 + 0 - 3.5 - 15.55) (3.65 - 0.5) 11 1.07 1150
      (108 * (1 + 0.60) * 0.110) (108 * (1 + 0.60) * 0.067) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          899 / 320 + 3627899 / 96000 * u +
          26444107 / 240000 * u ^ 2 + 7603 / 1000 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          28759271 / 13721600 + 331279865951 / 4116480000 * u +
          78871692083 / 686080000 * u ^ 2 + 298156133911 / 4116480000 * u ^ 3 +
          99548199 / 17152000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 6. -/
theorem self_wg_tests_6 :
    selfWGSeventeen (22.875 + 0 - 3 - 15.34) (3.65 - 1.15) 11 1.07 2000
      (108 * (1 + 0.60) * 0.125) (108 * (1 + 0.60) * 0.070) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          10601 / 1600 + 8477081 / 480000 * u +
          1880749 / 30000 * u ^ 2 + 81 / 125 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          12437671 / 14336000 + 192630001951 / 4300800000 * u +
          46395235667 / 716800000 * u ^ 2 + 136729682711 / 4300800000 * u ^ 3 +
          800039 / 17920000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 7. -/
theorem self_wg_tests_7 :
    selfWGSeventeen (22.875 + 0 - 3 - 15) (3.65 - 1.15) 11 1.07 2525
      (108 * (1 + 0.60) * 0.134) (108 * (1 + 0.60) * 0.077) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          541 / 64 + 91757 / 19200 * u +
          2575403 / 60000 * u ^ 2 + 81 / 125 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          100433551 / 394240000 + 2699286370631 / 118272000000 * u +
          19055473097 / 563200000 * u ^ 2 + 1738232353 / 86016000 * u ^ 3 +
          4430549 / 1792000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 8. -/
theorem self_wg_tests_8 :
    selfWGSeventeen (22.875 + 0.71 - 3 - 14.87) (3.65 - 1.15) 11 1.07 3090
      (108 * (1 + 0.60) * 0.143) (108 * (1 + 0.60) * 0.081) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          20749 / 1600 + 553023 / 160000 * u +
          133609 / 5000 * u ^ 2 + 81 / 125 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          8411039 / 5120000 + 6438225053 / 512000000 * u +
          3114004301 / 153600000 * u ^ 2 + 666508519 / 61440000 * u ^ 3 +
          2819557 / 768000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 9. -/
theorem self_wg_tests_9 :
    selfWGSeventeen (22.875 + 1.66 - 3.3 - 14.67) (3.65 - 1.1) 11.1 1.07 3690
      (108 * (1 + 0.60) * 0.153) (108 * (1 + 0.60) * 0.086) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          28059 / 1600 + 2311363 / 1760000 * u +
          23988711 / 2200000 * u ^ 2 + 38257 / 27500 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          4886853 / 1638400 + 5887631493 / 7045120000 * u +
          83555722223 / 17612800000 * u ^ 2 + 181130488997 / 176128000000 * u ^ 3 +
          11340595839 / 2201600000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 10. -/
theorem self_wg_tests_10 :
    selfWGSeventeen (22.875 + 3.90 - 3.85 - 14.88) (3.65 - 1) 11.4 1.07 4310
      (108 * (1 + 0.65) * 0.164) (108 * (1 + 0.65) * 0.092) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          40787 / 1600 + 81729097 / 5280000 * u +
          43391159 / 13200000 * u ^ 2 + 169711 / 55000 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          998508317 / 161920000 + 3550009699 / 2112000000 * u +
          103733937493 / 8096000000 * u ^ 2 + 16997666773 / 48576000000 * u ^ 3 +
          1455742597 / 202400000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 11. -/
theorem self_wg_tests_11 :
    selfWGSeventeen (22.875 + 7.50 - 4.75 - 15.48) (3.65 - 1) 12 1.07 4950
      (108 * (1 + 0.75) * 0.176) (108 * (1 + 0.75) * 0.099) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          58847 / 1600 + 79177759 / 1760000 * u +
          274083 / 880000 * u ^ 2 + 47681 / 11000 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          6788651 / 616000 + 833084477 / 61600000 * u +
          2436210023 / 61600000 * u ^ 2 + 75526379 / 30800000 * u ^ 3 +
          3006593 / 385000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 12. -/
theorem self_wg_tests_12 :
    selfWGSeventeen (22.875 + 14.60 - 4.75 - 16.05) (3.65 - 1) 12.5 1.07 5620
      (108 * (1 + 0.85) * 0.188) (108 * (1 + 0.85) * 0.107) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          23001 / 320 + 200978131 / 1056000 * u +
          11321537 / 264000 * u ^ 2 + 5913 / 1100 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          2678120043 / 68480000 + 3321096788483 / 20544000000 * u +
          153633193531 / 684800000 * u ^ 2 + 8289836471 / 164352000 * u ^ 3 +
          56597 / 6400 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

/-- Both tests in (WH17) for row 13. -/
theorem self_wg_tests_13 :
    selfWGSeventeen (22.875 + 30 - 4.75 - 17.98) (3.65 - 1) 13.8 1.07 7090
      (108 * (1 + 1.10) * 0.214) (108 * (1 + 1.10) * 0.115) := by
  intro u hu N K
  constructor
  · refine (add_nonneg (wg_tests_cubic u hu) (show 0 ≤
          230847 / 1600 + 2569923437 / 5280000 * u +
          1691789503 / 13200000 * u ^ 2 + 444487 / 55000 * u ^ 3 by positivity)).trans_eq ?_
    unfold N K
    ring
  · refine (add_nonneg (wg_tests_late u hu) (show 0 ≤
          915191877 / 10304000 + 1321316848877 / 3091200000 * u +
          1550847631909 / 2576000000 * u ^ 2 + 500586841499 / 3360000000 * u ^ 3 +
          124072171 / 14000000 * u ^ 4 by positivity)).trans_eq ?_
    unfold N K
    ring

end HarmonicMap
