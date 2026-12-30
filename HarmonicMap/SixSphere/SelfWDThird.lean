module

public import HarmonicMap.Defs.SelfWD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-nine certificates for (WJ3) on the radius interval [0.774, 0.949]

III.4E.3 of `main.tex`. The integer coefficients include the
binomial factors and the inverse ninth power of the interval
length, after clearing a common positive denominator.
-/

public section

namespace HarmonicMap

private theorem wd_third_even_0 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ selfWDK false r - 0.414 * (selfWDA false r + 14.68) := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      94527813997563426033712128 * v ^ 9 +
      881753540654397679626532352 * u * v ^ 8 +
      3647062220805769994106942208 * u ^ 2 * v ^ 7 +
      8779320892082477947527508352 * u ^ 3 * v ^ 6 +
      13555002782923096798882347328 * u ^ 4 * v ^ 5 +
      13920091342474627146320052128 * u ^ 5 * v ^ 4 +
      9507436204764215341924167952 * u ^ 6 * v ^ 3 +
      4164183701738345176038931208 * u ^ 7 * v ^ 2 +
      1061178050578657246299134752 * u ^ 8 * v +
      119857596119454857733280328 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1231494354248046875)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_third_even_1 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ 1.568 * selfWDA false r - selfWDK false r := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      96449257902948183524491264 * v ^ 9 +
      895009889695421348660862976 * u * v ^ 8 +
      3702922275595537800097378304 * u ^ 2 * v ^ 7 +
      8967036887185204295354750976 * u ^ 3 * v ^ 6 +
      14009973626803343525005988864 * u ^ 4 * v ^ 5 +
      14648673961641991870942411264 * u ^ 5 * v ^ 4 +
      10252246524178044308847595776 * u ^ 6 * v ^ 3 +
      4632143333319504260799410304 * u ^ 7 * v ^ 2 +
      1226175997035423762809074176 * u ^ 8 * v +
      144903609673175804527092864 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1231494354248046875)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_third_even_2 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 0 + 4.8 +
        0 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      2026029707103547242182771665408 * v ^ 9 +
      18162837018282498957113087331072 * u * v ^ 8 +
      72784556620884291677316727013888 * u ^ 2 * v ^ 7 +
      171171333924766460826696299721472 * u ^ 3 * v ^ 6 +
      260354128664056053270183866735808 * u ^ 4 * v ^ 5 +
      265528374794014979849100587509408 * u ^ 5 * v ^ 4 +
      181469802098016138905735864768672 * u ^ 6 * v ^ 3 +
      80063560700594665576926124011888 * u ^ 7 * v ^ 2 +
      20665095715832451313174793124122 * u ^ 8 * v +
      2373506086067733281674184499683 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 61574717712402343750000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_third_even_3 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 0 + 4.8 +
        0.10 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      349539211973513662445665166848 * v ^ 9 +
      4667043445560934979184748876032 * u * v ^ 8 +
      28930799082448430693718470921728 * u ^ 2 * v ^ 7 +
      102524376501577603221646517938432 * u ^ 3 * v ^ 6 +
      225055944634334384340642269309248 * u ^ 4 * v ^ 5 +
      317342401326377742376280511930848 * u ^ 5 * v ^ 4 +
      288711628066058739330229231681632 * u ^ 6 * v ^ 3 +
      164227022842373232476872008059728 * u ^ 7 * v ^ 2 +
      53230185266762401157586084030582 * u ^ 8 * v +
      7517251603368629878654291726873 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 153936794281005859375000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_third_even_4 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ selfWDA false r - 0.705 * 14.68 - 13.6 -
      0 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      128224409708919303696384 * v ^ 9 +
      1555889935180721166637056 * u * v ^ 8 +
      7907655234671111224986624 * u ^ 2 * v ^ 7 +
      22585642371353083139565056 * u ^ 3 * v ^ 6 +
      40432638536751752678601984 * u ^ 4 * v ^ 5 +
      47391313714499958525216384 * u ^ 5 * v ^ 4 +
      36542834396826756677793856 * u ^ 6 * v ^ 3 +
      17934293284283185004078624 * u ^ 7 * v ^ 2 +
      5095512931813386544944256 * u ^ 8 * v +
      639726204454978594525984 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 9851954833984375)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_third_even_5 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ selfWDA false r - 0.705 * 14.68 - 13.6 -
      0.10 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      4247500908919303696384 * v ^ 9 +
      627343835980721166637056 * u * v ^ 8 +
      4963623157871111224986624 * u ^ 2 * v ^ 7 +
      17562648272153083139565056 * u ^ 3 * v ^ 6 +
      35741856507951752678601984 * u ^ 4 * v ^ 5 +
      45618328805699958525216384 * u ^ 5 * v ^ 4 +
      37355434537626756677793856 * u ^ 6 * v ^ 3 +
      19158542807483185004078624 * u ^ 7 * v ^ 2 +
      5625865392613386544944256 * u ^ 8 * v +
      724163375654978594525984 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 9851954833984375)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.774, 0.949] in even parity. -/
theorem self_wd_third_even (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    selfWDTest false r 14.68 (108 * (1 - r ^ 2)) 0 4.8 13.6 := by
  refine ⟨wd_third_even_0 r hl hr, wd_third_even_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_third_even_2 r hl hr
    · exact wd_third_even_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_third_even_4 r hl hr
    · exact wd_third_even_5 r hl hr

private theorem wd_third_odd_0 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ selfWDK true r - 0.414 * (selfWDA true r + 14.68) := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      110566197698175236279734272 * v ^ 9 +
      1017267828926502020046645248 * u * v ^ 8 +
      4147387290663874387510408192 * u ^ 2 * v ^ 7 +
      9833140678264911135524469248 * u ^ 3 * v ^ 6 +
      14938933768970340706293859072 * u ^ 4 * v ^ 5 +
      15078659716635047300697894272 * u ^ 5 * v ^ 4 +
      10108994289642754546967539648 * u ^ 6 * v ^ 3 +
      4339268996094575550832244192 * u ^ 7 * v ^ 2 +
      1081705032020158266513662848 * u ^ 8 * v +
      119249359074267136463951072 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1231494354248046875)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_third_odd_1 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ 1.568 * selfWDA true r - selfWDK true r := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      294602239442659974669991936 * v ^ 9 +
      2770370459717982687359565824 * u * v ^ 8 +
      11596567228403490242472656896 * u ^ 2 * v ^ 7 +
      28362153445798597438400077824 * u ^ 3 * v ^ 6 +
      44667518877716197518191374336 * u ^ 4 * v ^ 5 +
      46979273742599627614748071936 * u ^ 5 * v ^ 4 +
      32999291458744349928393473024 * u ^ 6 * v ^ 3 +
      14928338933438902261582224896 * u ^ 7 * v ^ 2 +
      3946797671189352265957914624 * u ^ 8 * v +
      464640893940939927595470336 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1231494354248046875)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_third_odd_2 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 0 + 9 +
        0 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      933681885722850071072169461248 * v ^ 9 +
      8085440671752549197678111845632 * u * v ^ 8 +
      30892904099601843119822596080128 * u ^ 2 * v ^ 7 +
      68221891416377061472737391628032 * u ^ 3 * v ^ 6 +
      95698641504912187841242168323648 * u ^ 4 * v ^ 5 +
      88074728510121629555090415425248 * u ^ 5 * v ^ 4 +
      52853489138001900323879289331232 * u ^ 6 * v ^ 3 +
      19741285571807179953611202118128 * u ^ 7 * v ^ 2 +
      4089215857138854227983055490182 * u ^ 8 * v +
      344586250203951424016679153773 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 15393679428100585937500)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_third_odd_3 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 0 + 9 +
        0.10 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1727537250942791522434905253888 * v ^ 9 +
      15581529356765565533372129371392 * u * v ^ 8 +
      62963289903223853810052313351168 * u ^ 2 * v ^ 7 +
      149777351637457395761504608385792 * u ^ 3 * v ^ 6 +
      231355228636356923670710052748288 * u ^ 4 * v ^ 5 +
      240793554433854785364775798737888 * u ^ 5 * v ^ 4 +
      168906062223260920511399196364992 * u ^ 6 * v ^ 3 +
      76986427973826556019390214229168 * u ^ 7 * v ^ 2 +
      20678219733789297805061286991192 * u ^ 8 * v +
      2491474220518870890157240313413 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 38484198570251464843750)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_third_odd_4 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ selfWDA true r - 0.705 * 14.68 - 34 -
      0 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      307486560421734564642816 * v ^ 9 +
      3745696925091748404895744 * u * v ^ 8 +
      19096488667364746135064576 * u ^ 2 * v ^ 7 +
      54675632976523456318367744 * u ^ 3 * v ^ 6 +
      98051657163858150603017216 * u ^ 4 * v ^ 5 +
      115046324841834834769122816 * u ^ 5 * v ^ 4 +
      88734500389511989430578944 * u ^ 6 * v ^ 3 +
      43523895325708685008072576 * u ^ 7 * v ^ 2 +
      12347876575455878907948544 * u ^ 8 * v +
      1546459287453775140793216 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 9851954833984375)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_third_odd_5 (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    0 ≤ selfWDA true r - 0.705 * 14.68 - 34 -
      0.10 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.774
  let v := 0.949 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      183509651621734564642816 * v ^ 9 +
      2817150825891748404895744 * u * v ^ 8 +
      16152456590564746135064576 * u ^ 2 * v ^ 7 +
      49652638877323456318367744 * u ^ 3 * v ^ 6 +
      93360875135058150603017216 * u ^ 4 * v ^ 5 +
      113273339933034834769122816 * u ^ 5 * v ^ 4 +
      89547100530311989430578944 * u ^ 6 * v ^ 3 +
      44748144848908685008072576 * u ^ 7 * v ^ 2 +
      12878229036255878907948544 * u ^ 8 * v +
      1630896458653775140793216 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 9851954833984375)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.774, 0.949] in odd parity. -/
theorem self_wd_third_odd (r : ℝ) (hl : 0.774 ≤ r) (hr : r ≤ 0.949) :
    selfWDTest true r 14.68 (108 * (1 - r ^ 2)) 0 9 34 := by
  refine ⟨wd_third_odd_0 r hl hr, wd_third_odd_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_third_odd_2 r hl hr
    · exact wd_third_odd_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_third_odd_4 r hl hr
    · exact wd_third_odd_5 r hl hr

end HarmonicMap
