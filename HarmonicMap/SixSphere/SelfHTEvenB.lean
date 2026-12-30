module

public import HarmonicMap.Defs.SelfHTBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The even antipodal bounds in the first direction

III.5B.3, (HT5) of `main.tex`. The polynomial difference in each block
has nonnegative degree-twelve Bernstein coefficients on the full interval.
-/

public section

namespace HarmonicMap

private theorem ht_even_b_0 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB false 0 r / 12 ≤
      selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling false r -
      selfHTBlockB false 0 r / 12 =
      (81638058578110650000 * (1 - r) ^ 12 +
        925179705137872800000 * r * (1 - r) ^ 11 +
        4666202894612031003000 * r ^ 2 * (1 - r) ^ 10 +
        13762299093622597980000 * r ^ 3 * (1 - r) ^ 9 +
        26169042254423846781465 * r ^ 4 * (1 - r) ^ 8 +
        32676796529912427381720 * r ^ 5 * (1 - r) ^ 7 +
        25865401845935434998600 * r ^ 6 * (1 - r) ^ 6 +
        10577295306654158063520 * r ^ 7 * (1 - r) ^ 5 +
        21458819068622618760 * r ^ 8 * (1 - r) ^ 4 +
        3798361564136203680 * r ^ 9 * (1 - r) ^ 3 +
        1733499066933162698400 * r ^ 10 * (1 - r) ^ 2 +
        766692083731664724480 * r ^ 11 * (1 - r) +
        67540971610107127440 * r ^ 12) /
        99792000000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_even_b_1 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB false 1 r / 12 ≤
      selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling false r -
      selfHTBlockB false 1 r / 12 =
      (58690101323700000 * (1 - r) ^ 12 +
        406271737386900000 * r * (1 - r) ^ 11 +
        2732500376442144000 * r ^ 2 * (1 - r) ^ 10 +
        1341132907136715000 * r ^ 3 * (1 - r) ^ 9 +
        47768450363642886570 * r ^ 4 * (1 - r) ^ 8 +
        6057126548301157560 * r ^ 5 * (1 - r) ^ 7 +
        2813649952005307800 * r ^ 6 * (1 - r) ^ 6 +
        20873196460234308960 * r ^ 7 * (1 - r) ^ 5 +
        789449705395671030480 * r ^ 8 * (1 - r) ^ 4 +
        3016935103213015316640 * r ^ 9 * (1 - r) ^ 3 +
        2833279472462893423200 * r ^ 10 * (1 - r) ^ 2 +
        737846031056139815040 * r ^ 11 * (1 - r) +
        79055976200937120 * r ^ 12) /
        99792000000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_even_b_2 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB false 2 r / 12 ≤
      selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling false r -
      selfHTBlockB false 2 r / 12 =
      (69731420014629450000 * (1 - r) ^ 12 +
        830376613706963400000 * r * (1 - r) ^ 11 +
        4454833003809743709000 * r ^ 2 * (1 - r) ^ 10 +
        14215022366386031190000 * r ^ 3 * (1 - r) ^ 9 +
        29915671807860077384145 * r ^ 4 * (1 - r) ^ 8 +
        43088427635422145213160 * r ^ 5 * (1 - r) ^ 7 +
        42613688395706406085800 * r ^ 6 * (1 - r) ^ 6 +
        27759547731620169178560 * r ^ 7 * (1 - r) ^ 5 +
        10807660786898672900280 * r ^ 8 * (1 - r) ^ 4 +
        2632161160740027803040 * r ^ 9 * (1 - r) ^ 3 +
        810017789755722055200 * r ^ 10 * (1 - r) ^ 2 +
        211000925971357885440 * r ^ 11 * (1 - r) +
        11294693219338618320 * r ^ 12) /
        49896000000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_even_b_3 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB false 3 r / 12 ≤
      selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling false r -
      selfHTBlockB false 3 r / 12 =
      (6506700798663450000 * (1 - r) ^ 12 +
        77490983366319600000 * r * (1 - r) ^ 11 +
        415711547012204289000 * r ^ 2 * (1 - r) ^ 10 +
        1326699657318505932000 * r ^ 3 * (1 - r) ^ 9 +
        2790855543390576745545 * r ^ 4 * (1 - r) ^ 8 +
        4021425055931445522360 * r ^ 5 * (1 - r) ^ 7 +
        3977202552933877759800 * r ^ 6 * (1 - r) ^ 6 +
        2590334503045609541760 * r ^ 7 * (1 - r) ^ 5 +
        987663014633324909880 * r ^ 8 * (1 - r) ^ 4 +
        165216772250055519840 * r ^ 9 * (1 - r) ^ 3 +
        47541111523567200 * r ^ 10 * (1 - r) ^ 2 +
        17525595829674240 * r ^ 11 * (1 - r) +
        1052063207772912720 * r ^ 12) /
        1995840000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_even_b_4 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB false 4 r / 12 ≤
      selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling false r -
      selfHTBlockB false 4 r / 12 =
      (3469174497523350000 * (1 - r) ^ 12 +
        41565411338289300000 * r * (1 - r) ^ 11 +
        224660266132952727000 * r ^ 2 * (1 - r) ^ 10 +
        724468175392213791000 * r ^ 3 * (1 - r) ^ 9 +
        1548147373422343012935 * r ^ 4 * (1 - r) ^ 8 +
        2289842715182702082480 * r ^ 5 * (1 - r) ^ 7 +
        2371203942831333086400 * r ^ 6 * (1 - r) ^ 6 +
        1689172716934204951680 * r ^ 7 * (1 - r) ^ 5 +
        791614906878911262840 * r ^ 8 * (1 - r) ^ 4 +
        238499458947839517120 * r ^ 9 * (1 - r) ^ 3 +
        53267056045203369600 * r ^ 10 * (1 - r) ^ 2 +
        11539386948037576320 * r ^ 11 * (1 - r) +
        1866932817902958960 * r ^ 12) /
        798336000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_even_b_5 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockB false 5 r / 12 ≤
      selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfHTCeiling false r -
      selfHTBlockB false 5 r / 12 =
      (946254537523350000 * (1 - r) ^ 12 +
        11415694389729300000 * r * (1 - r) ^ 11 +
        62318997371384127000 * r ^ 2 * (1 - r) ^ 10 +
        203563784993887791000 * r ^ 3 * (1 - r) ^ 9 +
        442230030450761212935 * r ^ 4 * (1 - r) ^ 8 +
        668365219183391682480 * r ^ 5 * (1 - r) ^ 7 +
        713456133270336086400 * r ^ 6 * (1 - r) ^ 6 +
        532340136547429351680 * r ^ 7 * (1 - r) ^ 5 +
        270015641886380262840 * r ^ 8 * (1 - r) ^ 4 +
        93926607456366717120 * r ^ 9 * (1 - r) ^ 3 +
        24735534259992969600 * r ^ 10 * (1 - r) ^ 2 +
        4973507235733576320 * r ^ 11 * (1 - r) +
        575853113042958960 * r ^ 12) /
        285120000000000 := by
    norm_num [selfHTCeiling, selfHTBlockB, selfHTBlock]
    ring
  rw [he]
  positivity

/-- The even blocks in the first direction, including the tangential complement. -/
theorem self_ht_even_b {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℕ) (hp : p ≤ 5) :
    selfHTBlockB false p r / 12 ≤
      selfHTCeiling false r := by
  interval_cases p
  · exact ht_even_b_0 hr hr'
  · exact ht_even_b_1 hr hr'
  · exact ht_even_b_2 hr hr'
  · exact ht_even_b_3 hr hr'
  · exact ht_even_b_4 hr hr'
  · exact ht_even_b_5 hr hr'

end HarmonicMap
