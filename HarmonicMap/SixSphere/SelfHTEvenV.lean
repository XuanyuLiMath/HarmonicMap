module

public import HarmonicMap.Defs.SelfHTBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The even antipodal bounds in the second direction

III.5B.3, (HT5) of `main.tex`. The polynomial difference in each block
has nonnegative degree-twelve Bernstein coefficients on the full interval.
-/

public section

namespace HarmonicMap

private theorem ht_even_v_0 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV false 0 r / 160 ≤
      76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r -
      selfHTBlockV false 0 r / 160 =
      (98269286130892800000 * (1 - r) ^ 12 +
        843491213801913600000 * r * (1 - r) ^ 11 +
        3199713600465836685000 * r ^ 2 * (1 - r) ^ 10 +
        7210427137017714225000 * r ^ 3 * (1 - r) ^ 9 +
        11560488029959859471250 * r ^ 4 * (1 - r) ^ 8 +
        16498249400483089470000 * r ^ 5 * (1 - r) ^ 7 +
        23879979995897195408700 * r ^ 6 * (1 - r) ^ 6 +
        30934152964211237017200 * r ^ 7 * (1 - r) ^ 5 +
        29745868850270802229770 * r ^ 8 * (1 - r) ^ 4 +
        18619772855918372911080 * r ^ 9 * (1 - r) ^ 3 +
        6891879831502137706080 * r ^ 10 * (1 - r) ^ 2 +
        1330499316205205269200 * r ^ 11 * (1 - r) +
        89000326091316717000 * r ^ 12) /
        26611200000000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_even_v_1 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV false 1 r / 160 ≤
      76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r -
      selfHTBlockV false 1 r / 160 =
      (196151409532108800000 * (1 - r) ^ 12 +
        1677937430598105600000 * r * (1 - r) ^ 11 +
        6320019889031315197500 * r ^ 2 * (1 - r) ^ 10 +
        14043806814263306850000 * r ^ 3 * (1 - r) ^ 9 +
        22001138203208120302500 * r ^ 4 * (1 - r) ^ 8 +
        30764046458186007120000 * r ^ 5 * (1 - r) ^ 7 +
        44669842456401729497700 * r ^ 6 * (1 - r) ^ 6 +
        58867358092710703351200 * r ^ 7 * (1 - r) ^ 5 +
        57465644307841503615420 * r ^ 8 * (1 - r) ^ 4 +
        36317568614522593693680 * r ^ 9 * (1 - r) ^ 3 +
        13518330673107132013680 * r ^ 10 * (1 - r) ^ 2 +
        2618398918981804543200 * r ^ 11 * (1 - r) +
        175203452308620582000 * r ^ 12) /
        53222400000000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_even_v_2 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV false 2 r / 160 ≤
      76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r -
      selfHTBlockV false 2 r / 160 =
      (98439329569996800000 * (1 - r) ^ 12 +
        843839794975161600000 * r * (1 - r) ^ 11 +
        3189747150797187172500 * r ^ 2 * (1 - r) ^ 10 +
        7130818164884562225000 * r ^ 3 * (1 - r) ^ 9 +
        11265696928976302890000 * r ^ 4 * (1 - r) ^ 8 +
        15830744267759125320000 * r ^ 5 * (1 - r) ^ 7 +
        22871276859107464949700 * r ^ 6 * (1 - r) ^ 6 +
        29883934229209467838200 * r ^ 7 * (1 - r) ^ 5 +
        28991185406864930292120 * r ^ 8 * (1 - r) ^ 4 +
        18254614627408592220480 * r ^ 9 * (1 - r) ^ 3 +
        6779925431228729490480 * r ^ 10 * (1 - r) ^ 2 +
        1311435783909395575200 * r ^ 11 * (1 - r) +
        87722795198228652000 * r ^ 12) /
        26611200000000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_even_v_3 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV false 3 r / 160 ≤
      76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r -
      selfHTBlockV false 3 r / 160 =
      (3956966505676800000 * (1 - r) ^ 12 +
        34013382715065600000 * r * (1 - r) ^ 11 +
        129175870366902397500 * r ^ 2 * (1 - r) ^ 10 +
        291041513675537625000 * r ^ 3 * (1 - r) ^ 9 +
        464768027952238395000 * r ^ 4 * (1 - r) ^ 8 +
        657161559439224840000 * r ^ 5 * (1 - r) ^ 7 +
        943456708012650608700 * r ^ 6 * (1 - r) ^ 6 +
        1219370978920598242200 * r ^ 7 * (1 - r) ^ 5 +
        1173426789764953397520 * r ^ 8 * (1 - r) ^ 4 +
        735295535504199442080 * r ^ 9 * (1 - r) ^ 3 +
        272304222298491232080 * r ^ 10 * (1 - r) ^ 2 +
        52576701992028799200 * r ^ 11 * (1 - r) +
        3515368823604792000 * r ^ 12) /
        1064448000000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_even_v_4 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV false 4 r / 160 ≤
      76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r -
      selfHTBlockV false 4 r / 160 =
      (1587789678182400000 * (1 - r) ^ 12 +
        13636034836300800000 * r * (1 - r) ^ 11 +
        51838558744478467500 * r ^ 2 * (1 - r) ^ 10 +
        117392865528361500000 * r ^ 3 * (1 - r) ^ 9 +
        189695682308906235000 * r ^ 4 * (1 - r) ^ 8 +
        272063037435332220000 * r ^ 5 * (1 - r) ^ 7 +
        391936176615364019100 * r ^ 6 * (1 - r) ^ 6 +
        503224625347114809600 * r ^ 7 * (1 - r) ^ 5 +
        480536799980304735360 * r ^ 8 * (1 - r) ^ 4 +
        299517600070356877440 * r ^ 9 * (1 - r) ^ 3 +
        110605971180643147440 * r ^ 10 * (1 - r) ^ 2 +
        21342392096380185600 * r ^ 11 * (1 - r) +
        1433289428519256000 * r ^ 12) /
        425779200000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

private theorem ht_even_v_5 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfHTBlockV false 5 r / 160 ≤
      76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : 76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r -
      selfHTBlockV false 5 r / 160 =
      (565755369062400000 * (1 - r) ^ 12 +
        4850094539980800000 * r * (1 - r) ^ 11 +
        18401410802464717500 * r ^ 2 * (1 - r) ^ 10 +
        41639270739264000000 * r ^ 3 * (1 - r) ^ 9 +
        67589221219889985000 * r ^ 4 * (1 - r) ^ 8 +
        98269272537062220000 * r ^ 5 * (1 - r) ^ 7 +
        143679856821862769100 * r ^ 6 * (1 - r) ^ 6 +
        185817904359687309600 * r ^ 7 * (1 - r) ^ 5 +
        177878296570775985360 * r ^ 8 * (1 - r) ^ 4 +
        111155297083971877440 * r ^ 9 * (1 - r) ^ 3 +
        41281528637518147440 * r ^ 10 * (1 - r) ^ 2 +
        8060040018880185600 * r ^ 11 * (1 - r) +
        559278639824256000 * r ^ 12) /
        152064000000000 := by
    norm_num [selfHTCeiling, selfHTBlockV, selfHTBlock]
    ring
  rw [he]
  positivity

/-- The even blocks in the second direction, including the tangential complement. -/
theorem self_ht_even_v {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℕ) (hp : p ≤ 5) :
    selfHTBlockV false p r / 160 ≤
      76 * (114.3 - 171.5 * r + 143 * r ^ 2) - selfHTCeiling false r := by
  interval_cases p
  · exact ht_even_v_0 hr hr'
  · exact ht_even_v_1 hr hr'
  · exact ht_even_v_2 hr hr'
  · exact ht_even_v_3 hr hr'
  · exact ht_even_v_4 hr hr'
  · exact ht_even_v_5 hr hr'

end HarmonicMap
