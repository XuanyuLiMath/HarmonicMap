module

public import HarmonicMap.Defs.SelfHTBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The odd antipodal bounds in the second direction

III.5B.3, (HT5) of `main.tex`. The polynomial difference in each block
has nonnegative degree-twelve Bernstein coefficients on the full interval.
-/

public section

namespace HarmonicMap

private theorem ht_odd_v_0 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV true 0 r / 160 ≤
      60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r -
      selfHTBlockV true 0 r / 160 =
      (55759956321484800000 * (1 - r) ^ 12 +
        408430524073017600000 * r * (1 - r) ^ 11 +
        1173516772348959885000 * r ^ 2 * (1 - r) ^ 10 +
        1524849979124466225000 * r ^ 3 * (1 - r) ^ 9 +
        826143037924234511250 * r ^ 4 * (1 - r) ^ 8 +
        1936829753414345790000 * r ^ 5 * (1 - r) ^ 7 +
        9123145327459967888700 * r ^ 6 * (1 - r) ^ 6 +
        19391594038031601817200 * r ^ 7 * (1 - r) ^ 5 +
        22784562216134917429770 * r ^ 8 * (1 - r) ^ 4 +
        15232341538043362351080 * r ^ 9 * (1 - r) ^ 3 +
        5793973132642533226080 * r ^ 10 * (1 - r) ^ 2 +
        1098651433413929749200 * r ^ 11 * (1 - r) +
        62084739149134317000 * r ^ 12) /
        26611200000000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_odd_v_1 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV true 1 r / 160 ≤
      60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r -
      selfHTBlockV true 1 r / 160 =
      (111078295592140800000 * (1 - r) ^ 12 +
        807162599286489600000 * r * (1 - r) ^ 11 +
        2264184479029062397500 * r ^ 2 * (1 - r) ^ 10 +
        2662194862098698850000 * r ^ 3 * (1 - r) ^ 9 +
        512393649581148142500 * r ^ 4 * (1 - r) ^ 8 +
        1616746354404405840000 * r ^ 5 * (1 - r) ^ 7 +
        15139223438683375577700 * r ^ 6 * (1 - r) ^ 6 +
        35780270430788604151200 * r ^ 7 * (1 - r) ^ 5 +
        43551540620721682815420 * r ^ 8 * (1 - r) ^ 4 +
        29551791833323243933680 * r ^ 9 * (1 - r) ^ 3 +
        11327173557398413933680 * r ^ 10 * (1 - r) ^ 2 +
        2155972260446042623200 * r ^ 11 * (1 - r) +
        121520127909670182000 * r ^ 12) /
        53222400000000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_odd_v_2 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV true 2 r / 160 ≤
      60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r -
      selfHTBlockV true 2 r / 160 =
      (55861931859148800000 * (1 - r) ^ 12 +
        407962290428985600000 * r * (1 - r) ^ 11 +
        1159248130469686372500 * r ^ 2 * (1 - r) ^ 10 +
        1432168961518674225000 * r ^ 3 * (1 - r) ^ 9 +
        506283724996025130000 * r ^ 4 * (1 - r) ^ 8 +
        1238748608635239240000 * r ^ 5 * (1 - r) ^ 7 +
        8093255089615363829700 * r ^ 6 * (1 - r) ^ 6 +
        18338913041076296638200 * r ^ 7 * (1 - r) ^ 5 +
        22040515749168981492120 * r ^ 8 * (1 - r) ^ 4 +
        14878540627721920860480 * r ^ 9 * (1 - r) ^ 3 +
        5687839084882238610480 * r ^ 10 * (1 - r) ^ 2 +
        1081174284926606455200 * r ^ 11 * (1 - r) +
        60992020112814252000 * r ^ 12) /
        26611200000000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_odd_v_3 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV true 3 r / 160 ≤
      60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r -
      selfHTBlockV true 3 r / 160 =
      (2251692424396800000 * (1 - r) ^ 12 +
        16552144459065600000 * r * (1 - r) ^ 11 +
        47818239403062397500 * r ^ 2 * (1 - r) ^ 10 +
        62677240085777625000 * r ^ 3 * (1 - r) ^ 9 +
        33589317010798395000 * r ^ 4 * (1 - r) ^ 8 +
        72503300688504840000 * r ^ 5 * (1 - r) ^ 7 +
        351657849999210608700 * r ^ 6 * (1 - r) ^ 6 +
        757491339012758242200 * r ^ 7 * (1 - r) ^ 5 +
        895740386703193397520 * r ^ 8 * (1 - r) ^ 4 +
        600616009698759442080 * r ^ 9 * (1 - r) ^ 3 +
        228807019725051232080 * r ^ 10 * (1 - r) ^ 2 +
        43417006314588799200 * r ^ 11 * (1 - r) +
        2452051799604792000 * r ^ 12) /
        1064448000000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_odd_v_4 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV true 4 r / 160 ≤
      60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r -
      selfHTBlockV true 4 r / 160 =
      (904953382502400000 * (1 - r) ^ 12 +
        6678350317900800000 * r * (1 - r) ^ 11 +
        19628211467678467500 * r ^ 2 * (1 - r) ^ 10 +
        27736518095401500000 * r ^ 3 * (1 - r) ^ 9 +
        22240203693866235000 * r ^ 4 * (1 - r) ^ 8 +
        48012285020612220000 * r ^ 5 * (1 - r) ^ 7 +
        168552684073924019100 * r ^ 6 * (1 - r) ^ 6 +
        331341798810154809600 * r ^ 7 * (1 - r) ^ 5 +
        378284307139344735360 * r ^ 8 * (1 - r) ^ 4 +
        249856376495316877440 * r ^ 9 * (1 - r) ^ 3 +
        94539240968803147440 * r ^ 10 * (1 - r) ^ 2 +
        17929828578940185600 * r ^ 11 * (1 - r) +
        1029363345959256000 * r ^ 12) /
        425779200000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_odd_v_5 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV true 5 r / 160 ≤
      60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r -
      selfHTBlockV true 5 r / 160 =
      (321723061862400000 * (1 - r) ^ 12 +
        2357218149580800000 * r * (1 - r) ^ 11 +
        6818270143264717500 * r ^ 2 * (1 - r) ^ 10 +
        9228958035264000000 * r ^ 3 * (1 - r) ^ 9 +
        6609124195889985000 * r ^ 4 * (1 - r) ^ 8 +
        15875887986662220000 * r ^ 5 * (1 - r) ^ 7 +
        60527733737062769100 * r ^ 6 * (1 - r) ^ 6 +
        121007984257287309600 * r ^ 7 * (1 - r) ^ 5 +
        138877530106775985360 * r ^ 8 * (1 - r) ^ 4 +
        92160070459971877440 * r ^ 9 * (1 - r) ^ 3 +
        35117948938318147440 * r ^ 10 * (1 - r) ^ 2 +
        6755087596480185600 * r ^ 11 * (1 - r) +
        407092988624256000 * r ^ 12) /
        152064000000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

/-- The odd blocks in the second direction, including the tangential complement. -/
theorem self_ht_odd_v {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℕ) (hp : p ≤ 5) :
    selfHTBlockV true p r / 160 ≤
      60 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling true r := by
  interval_cases p
  · exact ht_odd_v_0 hr hr'
  · exact ht_odd_v_1 hr hr'
  · exact ht_odd_v_2 hr hr'
  · exact ht_odd_v_3 hr hr'
  · exact ht_odd_v_4 hr hr'
  · exact ht_odd_v_5 hr hr'

end HarmonicMap
