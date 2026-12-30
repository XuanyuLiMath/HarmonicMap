module

public import HarmonicMap.Defs.SelfWD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-nine certificates for (WJ3) on the radius interval [0.447, 0.548]

III.4E.3 of `main.tex`. The integer coefficients include the
binomial factors and the inverse ninth power of the interval
length, after clearing a common positive denominator.
-/

public section

namespace HarmonicMap

private theorem wd_sixth_even_0 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ selfWDK false r - 0.414 * (selfWDA false r + 0) := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      9659764921372779336564867000 * v ^ 9 +
      89643687270868063288272530000 * u * v ^ 8 +
      369373509681023821333087051000 * u ^ 2 * v ^ 7 +
      887007488938061582256018860000 * u ^ 3 * v ^ 6 +
      1368116606465316343452404272000 * u ^ 4 * v ^ 5 +
      1405615696076653856304375488000 * u ^ 5 * v ^ 4 +
      961999884414000749666248960000 * u ^ 6 * v ^ 3 +
      422931203962421720643789824000 * u ^ 7 * v ^ 2 +
      108384486398667136725913600000 * u ^ 8 * v +
      12336175632375608021762048000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1093685272684360901)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_sixth_even_1 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ 1.568 * selfWDA false r - selfWDK false r := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      9515687447554304348469296000 * v ^ 9 +
      85809783476519025999972640000 * u * v ^ 8 +
      344006127584914609057293488000 * u ^ 2 * v ^ 7 +
      804702186823959997639039680000 * u ^ 3 * v ^ 6 +
      1210458466334260805474951936000 * u ^ 4 * v ^ 5 +
      1214266194569581529745746944000 * u ^ 5 * v ^ 4 +
      812339548886103440877588480000 * u ^ 6 * v ^ 3 +
      349492831369378603938496512000 * u ^ 7 * v ^ 2 +
      87746771320990168149196800000 * u ^ 8 * v +
      9795605334384170584244224000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1093685272684360901)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_sixth_even_2 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 8 + 3.26 +
        0 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      2532530759329008671356600101289 * v ^ 9 +
      22166434633310163390785000003484 * u * v ^ 8 +
      86101785394979178225664598314624 * u ^ 2 * v ^ 7 +
      194798281224412998482690609890304 * u ^ 3 * v ^ 6 +
      282875355973604990221201514402304 * u ^ 4 * v ^ 5 +
      273413413040480747837262540609536 * u ^ 5 * v ^ 4 +
      175890970578614046264667999830016 * u ^ 6 * v ^ 3 +
      72620204392276317896721318936576 * u ^ 7 * v ^ 2 +
      17460259076900934427866723844096 * u ^ 8 * v +
      1862568490943205098467533520896 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 437474109073744360400)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_sixth_even_3 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 8 + 3.26 +
        0.10 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      3845966196322855886861150876059 * v ^ 9 +
      31852749820063327946979342974604 * u * v ^ 8 +
      116146872515068949419530070930944 * u ^ 2 * v ^ 7 +
      244286201828045056413238769409024 * u ^ 3 * v ^ 6 +
      325806645351008132567819580481024 * u ^ 4 * v ^ 5 +
      284780275826956138122679695702016 * u ^ 5 * v ^ 4 +
      162330986840241783583180935888896 * u ^ 6 * v ^ 3 +
      57746842131740501847586448736256 * u ^ 7 * v ^ 2 +
      11486006337166688043148914917376 * u ^ 8 * v +
      950407629150331954389392818176 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1093685272684360901000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_sixth_even_4 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ selfWDA false r - 0.705 * 0 - 0 -
      0 * (0 - 1.63 * 0) := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      16616509851756571650809500000 * v ^ 9 +
      152039402727371827806105000000 * u * v ^ 8 +
      618179928306705745572253500000 * u ^ 2 * v ^ 7 +
      1465952925270382651555510000000 * u ^ 3 * v ^ 6 +
      2234467134141747962675352000000 * u ^ 4 * v ^ 5 +
      2270261603679580057235808000000 * u ^ 5 * v ^ 4 +
      1537555834748790459743360000000 * u ^ 6 * v ^ 3 +
      669344917965164925981184000000 * u ^ 7 * v ^ 2 +
      169957762322060056217600000000 * u ^ 8 * v +
      19178319728561333280768000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1093685272684360901)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_sixth_even_5 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ selfWDA false r - 0.705 * 0 - 0 -
      0.10 * (0 - 1.63 * 0) := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      16616509851756571650809500000 * v ^ 9 +
      152039402727371827806105000000 * u * v ^ 8 +
      618179928306705745572253500000 * u ^ 2 * v ^ 7 +
      1465952925270382651555510000000 * u ^ 3 * v ^ 6 +
      2234467134141747962675352000000 * u ^ 4 * v ^ 5 +
      2270261603679580057235808000000 * u ^ 5 * v ^ 4 +
      1537555834748790459743360000000 * u ^ 6 * v ^ 3 +
      669344917965164925981184000000 * u ^ 7 * v ^ 2 +
      169957762322060056217600000000 * u ^ 8 * v +
      19178319728561333280768000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1093685272684360901)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.447, 0.548] in even parity. -/
theorem self_wd_sixth_even (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    selfWDTest false r 0 0 8 3.26 0 := by
  refine ⟨wd_sixth_even_0 r hl hr, wd_sixth_even_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_sixth_even_2 r hl hr
    · exact wd_sixth_even_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_sixth_even_4 r hl hr
    · exact wd_sixth_even_5 r hl hr

private theorem wd_sixth_odd_0 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ selfWDK true r - 0.414 * (selfWDA true r + 0) := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      11794870791907023650829108000 * v ^ 9 +
      109201117571048003722097720000 * u * v ^ 8 +
      448902961095084297985311124000 * u ^ 2 * v ^ 7 +
      1075442645229788732950786640000 * u ^ 3 * v ^ 6 +
      1654800685403432288016219328000 * u ^ 4 * v ^ 5 +
      1696042719297146942940038912000 * u ^ 5 * v ^ 4 +
      1157906718629989909638999040000 * u ^ 6 * v ^ 3 +
      507777254944340540616421376000 * u ^ 7 * v ^ 2 +
      129792051324500812721766400000 * u ^ 8 * v +
      14733550202590111783780352000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1093685272684360901)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_sixth_odd_1 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ 1.568 * selfWDA true r - selfWDK true r := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      20118885503115427332125504000 * v ^ 9 +
      184168211711586304743359360000 * u * v ^ 8 +
      749409074886250774780270912000 * u ^ 2 * v ^ 7 +
      1779200338839833977616344320000 * u ^ 3 * v ^ 6 +
      2716058814703908628962724864000 * u ^ 4 * v ^ 5 +
      2764811961695829935917920256000 * u ^ 5 * v ^ 4 +
      1876782360357912612768235520000 * u ^ 6 * v ^ 3 +
      819218899148004908969689088000 * u ^ 7 * v ^ 2 +
      208658723485948612686643200000 * u ^ 8 * v +
      23628447541880929282686976000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1093685272684360901)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_sixth_odd_2 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 8 + 26 +
        0 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      646662834391926481762609138759 * v ^ 9 +
      5607890544189677153456955000804 * u * v ^ 8 +
      21539216391747927274823625034144 * u ^ 2 * v ^ 7 +
      48072034112333814313510658436224 * u ^ 3 * v ^ 6 +
      68671102516303061269903510708224 * u ^ 4 * v ^ 5 +
      65074691897382820293864861986816 * u ^ 5 * v ^ 4 +
      40878037403115966015195483037696 * u ^ 6 * v ^ 3 +
      16398944921217436416528245293056 * u ^ 7 * v ^ 2 +
      3807881398433136874384997810176 * u ^ 8 * v +
      389339068405640868364020350976 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 109368527268436090100)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_sixth_odd_3 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 8 + 26 +
        0.10 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1128809622940556032036264809379 * v ^ 9 +
      9409308284136498440378931878274 * u * v ^ 8 +
      34521498530926997485293860984064 * u ^ 2 * v ^ 7 +
      73017110194588142268239498140544 * u ^ 3 * v ^ 6 +
      97844600154609293329133436972544 * u ^ 4 * v ^ 5 +
      85797263470193638146457603869696 * u ^ 5 * v ^ 4 +
      48934065227727588476584786558976 * u ^ 6 * v ^ 3 +
      17335947025174495065823422939136 * u ^ 7 * v ^ 2 +
      3403102566822213453281156857856 * u ^ 8 * v +
      272447128044708728737663942656 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 273421318171090225250)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_sixth_odd_4 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ selfWDA true r - 0.705 * 0 - 0 -
      0 * (0 - 1.63 * 0) := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      27654901468823614369978000000 * v ^ 9 +
      254219522775246367821020000000 * u * v ^ 8 +
      1038398644697864014528234000000 * u ^ 2 * v ^ 7 +
      2473694093647853302051240000000 * u ^ 3 * v ^ 6 +
      3787573223663207033777248000000 * u ^ 4 * v ^ 5 +
      3865558649040707867294592000000 * u ^ 5 * v ^ 4 +
      2629713240024178962224640000000 * u ^ 6 * v ^ 3 +
      1149910012211737824598016000000 * u ^ 7 * v ^ 2 +
      293284900182365186662400000000 * u ^ 8 * v +
      33242632360893449797632000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1093685272684360901)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_sixth_odd_5 (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    0 ≤ selfWDA true r - 0.705 * 0 - 0 -
      0.10 * (0 - 1.63 * 0) := by
  let u := r - 0.447
  let v := 0.548 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      27654901468823614369978000000 * v ^ 9 +
      254219522775246367821020000000 * u * v ^ 8 +
      1038398644697864014528234000000 * u ^ 2 * v ^ 7 +
      2473694093647853302051240000000 * u ^ 3 * v ^ 6 +
      3787573223663207033777248000000 * u ^ 4 * v ^ 5 +
      3865558649040707867294592000000 * u ^ 5 * v ^ 4 +
      2629713240024178962224640000000 * u ^ 6 * v ^ 3 +
      1149910012211737824598016000000 * u ^ 7 * v ^ 2 +
      293284900182365186662400000000 * u ^ 8 * v +
      33242632360893449797632000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1093685272684360901)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.447, 0.548] in odd parity. -/
theorem self_wd_sixth_odd (r : ℝ) (hl : 0.447 ≤ r) (hr : r ≤ 0.548) :
    selfWDTest true r 0 0 8 26 0 := by
  refine ⟨wd_sixth_odd_0 r hl hr, wd_sixth_odd_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_sixth_odd_2 r hl hr
    · exact wd_sixth_odd_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_sixth_odd_4 r hl hr
    · exact wd_sixth_odd_5 r hl hr

end HarmonicMap
