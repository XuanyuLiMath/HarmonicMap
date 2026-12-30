module

public import HarmonicMap.Defs.SelfHTBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The odd antipodal bounds in the first direction

III.5B.3, (HT5) of `main.tex`. The polynomial difference in each block
has nonnegative degree-twelve Bernstein coefficients on the full interval.
-/

public section

namespace HarmonicMap

private theorem ht_odd_b_0 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB true 0 r / 12 ≤
      selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling true r -
      selfHTBlockB true 0 r / 12 =
      (86515690900750650000 * (1 - r) ^ 12 +
        983761779445552800000 * r * (1 - r) ^ 11 +
        4981276383064769403000 * r ^ 2 * (1 - r) ^ 10 +
        14759208237868381980000 * r ^ 3 * (1 - r) ^ 9 +
        28154171363095663581465 * r ^ 4 * (1 - r) ^ 8 +
        35483475913187825781720 * r ^ 5 * (1 - r) ^ 7 +
        28507651486572133398600 * r ^ 6 * (1 - r) ^ 6 +
        12168194339816735663520 * r ^ 7 * (1 - r) ^ 5 +
        27952876513020218760 * r ^ 8 * (1 - r) ^ 4 +
        7060731329067403680 * r ^ 9 * (1 - r) ^ 3 +
        1362686813712522698400 * r ^ 10 * (1 - r) ^ 2 +
        631647487029757524480 * r ^ 11 * (1 - r) +
        63763393356919927440 * r ^ 12) /
        99792000000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_odd_b_1 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB true 1 r / 12 ≤
      selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling true r -
      selfHTBlockB true 1 r / 12 =
      (41335330043700000 * (1 - r) ^ 12 +
        248500918026900000 * r * (1 - r) ^ 11 +
        3601309349905344000 * r ^ 2 * (1 - r) ^ 10 +
        9997803684968715000 * r ^ 3 * (1 - r) ^ 9 +
        9528024948389286570 * r ^ 4 * (1 - r) ^ 8 +
        5626857998944357560 * r ^ 5 * (1 - r) ^ 7 +
        3603983300548507800 * r ^ 6 * (1 - r) ^ 6 +
        4836263830239108960 * r ^ 7 * (1 - r) ^ 5 +
        272226141603535830480 * r ^ 8 * (1 - r) ^ 4 +
        3029467924279072916640 * r ^ 9 * (1 - r) ^ 3 +
        2544657716012173423200 * r ^ 10 * (1 - r) ^ 2 +
        632859782044434215040 * r ^ 11 * (1 - r) +
        47972917055337120 * r ^ 12) /
        99792000000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_odd_b_2 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB true 2 r / 12 ≤
      selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling true r -
      selfHTBlockB true 2 r / 12 =
      (66051502308549450000 * (1 - r) ^ 12 +
        786242844452003400000 * r * (1 - r) ^ 11 +
        4219613898687018909000 * r ^ 2 * (1 - r) ^ 10 +
        13478161346673983190000 * r ^ 3 * (1 - r) ^ 9 +
        28379024444587147784145 * r ^ 4 * (1 - r) ^ 8 +
        40982880262278900413160 * r ^ 5 * (1 - r) ^ 7 +
        40632989081914561285800 * r ^ 6 * (1 - r) ^ 6 +
        26546327290960741978560 * r ^ 7 * (1 - r) ^ 5 +
        10156260789075205700280 * r ^ 8 * (1 - r) ^ 4 +
        2645380409748901403040 * r ^ 9 * (1 - r) ^ 3 +
        727349784107802055200 * r ^ 10 * (1 - r) ^ 2 +
        181051562233156285440 * r ^ 11 * (1 - r) +
        14089023085297018320 * r ^ 12) /
        49896000000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_odd_b_3 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB true 3 r / 12 ≤
      selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling true r -
      selfHTBlockB true 3 r / 12 =
      (6163704606663450000 * (1 - r) ^ 12 +
        73376038791039600000 * r * (1 - r) ^ 11 +
        393734595628124289000 * r ^ 2 * (1 - r) ^ 10 +
        1257695117591305932000 * r ^ 3 * (1 - r) ^ 9 +
        2648454867496176745545 * r ^ 4 * (1 - r) ^ 8 +
        3824918774932725522360 * r ^ 5 * (1 - r) ^ 7 +
        3792316208090677759800 * r ^ 6 * (1 - r) ^ 6 +
        2477528246787529541760 * r ^ 7 * (1 - r) ^ 5 +
        940658309870924909880 * r ^ 8 * (1 - r) ^ 4 +
        166116360262455519840 * r ^ 9 * (1 - r) ^ 3 +
        28440756403567200 * r ^ 10 * (1 - r) ^ 2 +
        21884953909674240 * r ^ 11 * (1 - r) +
        1313696210172912720 * r ^ 12) /
        1995840000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_odd_b_4 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB true 4 r / 12 ≤
      selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling true r -
      selfHTBlockB true 4 r / 12 =
      (3306358305523350000 * (1 - r) ^ 12 +
        39428358340209300000 * r * (1 - r) ^ 11 +
        211739106386072727000 * r ^ 2 * (1 - r) ^ 10 +
        677010499773013791000 * r ^ 3 * (1 - r) ^ 9 +
        1430285384007943012935 * r ^ 4 * (1 - r) ^ 8 +
        2084952199740782082480 * r ^ 5 * (1 - r) ^ 7 +
        2114716987676133086400 * r ^ 6 * (1 - r) ^ 6 +
        1457977774075324951680 * r ^ 7 * (1 - r) ^ 5 +
        639644577352511262840 * r ^ 8 * (1 - r) ^ 4 +
        173483621538239517120 * r ^ 9 * (1 - r) ^ 3 +
        32342756636883369600 * r ^ 10 * (1 - r) ^ 2 +
        7624366718917576320 * r ^ 11 * (1 - r) +
        1647011208302958960 * r ^ 12) /
        798336000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_odd_b_5 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB true 5 r / 12 ≤
      selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling true r -
      selfHTBlockB true 5 r / 12 =
      (882387657523350000 * (1 - r) ^ 12 +
        10615077429729300000 * r * (1 - r) ^ 11 +
        57576881531384127000 * r ^ 2 * (1 - r) ^ 10 +
        186125845793887791000 * r ^ 3 * (1 - r) ^ 9 +
        398196097650761212935 * r ^ 4 * (1 - r) ^ 8 +
        589781585263391682480 * r ^ 5 * (1 - r) ^ 7 +
        612027544470336086400 * r ^ 6 * (1 - r) ^ 6 +
        437949449827429351680 * r ^ 7 * (1 - r) ^ 5 +
        206222893086380262840 * r ^ 8 * (1 - r) ^ 4 +
        65637001056366717120 * r ^ 9 * (1 - r) ^ 3 +
        15552389299992969600 * r ^ 10 * (1 - r) ^ 2 +
        3245680035733576320 * r ^ 11 * (1 - r) +
        469788473042958960 * r ^ 12) /
        285120000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

/-- The odd blocks in the first direction, including the tangential complement. -/
theorem self_ht_odd_b {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℕ) (hp : p ≤ 5) :
    selfHTBlockB true p r / 12 ≤
      selfHTCeiling true r := by
  interval_cases p
  · exact ht_odd_b_0 hr hr'
  · exact ht_odd_b_1 hr hr'
  · exact ht_odd_b_2 hr hr'
  · exact ht_odd_b_3 hr hr'
  · exact ht_odd_b_4 hr hr'
  · exact ht_odd_b_5 hr hr'

end HarmonicMap
