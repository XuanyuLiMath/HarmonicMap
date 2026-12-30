module

public import HarmonicMap.Defs.SelfWD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-nine certificates for (WJ3) on the radius interval [0.948, 0.988]

III.4E.3 of `main.tex`. The integer coefficients include the
binomial factors and the inverse ninth power of the interval
length, after clearing a common positive denominator.
-/

public section

namespace HarmonicMap

private theorem wd_second_even_0 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ selfWDK false r - 0.414 * (selfWDA false r + 11.02) := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1006156523178566600997 * v ^ 9 +
      9086202678788910762643 * u * v ^ 8 +
      36463875365750393462552 * u ^ 2 * v ^ 7 +
      85350319492016024582608 * u ^ 3 * v ^ 6 +
      128412150284988502714442 * u ^ 4 * v ^ 5 +
      128783130937706168463022 * u ^ 5 * v ^ 4 +
      86091975000711406394768 * u ^ 6 * v ^ 3 +
      36993192354612115806952 * u ^ 7 * v ^ 2 +
      9271234146519752659433 * u ^ 8 * v +
      1032545858025402216967 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 16000000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_second_even_1 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ 1.568 * selfWDA false r - selfWDK false r := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      68883621197502652421 * v ^ 9 +
      628400389512037730099 * u * v ^ 8 +
      2548365942727714832536 * u ^ 2 * v ^ 7 +
      6029641392420572683344 * u ^ 3 * v ^ 6 +
      9173251958080544647306 * u ^ 4 * v ^ 5 +
      9305755978825366523246 * u ^ 5 * v ^ 4 +
      6294721820578127230224 * u ^ 6 * v ^ 3 +
      2737812537340459301736 * u ^ 7 * v ^ 2 +
      694761018593490010569 * u ^ 8 * v +
      78374063078943134631 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1000000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_second_even_2 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 0 + 11.26 +
        0 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      180364252871389830953959 * v ^ 9 +
      1481067281111704896147261 * u * v ^ 8 +
      5378251324047819986465164 * u ^ 2 * v ^ 7 +
      11316178876758407934417396 * u ^ 3 * v ^ 6 +
      15166226138955736911723714 * u ^ 4 * v ^ 5 +
      13378359935692093244728934 * u ^ 5 * v ^ 4 +
      7725128041940579391859836 * u ^ 6 * v ^ 3 +
      2791309750296520626169764 * u ^ 7 * v ^ 2 +
      564118387636850988897871 * u ^ 8 * v +
      47172301591817408437189 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 400000000000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_second_even_3 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 0 + 11.26 +
        0.10 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      6216005255338175412685579 * v ^ 9 +
      66563207825765026394967741 * u * v ^ 8 +
      310478622650471505861618684 * u ^ 2 * v ^ 7 +
      831810560951178586423334676 * u ^ 3 * v ^ 6 +
      1415136554913086665291966234 * u ^ 4 * v ^ 5 +
      1589068239563566796889306054 * u ^ 5 * v ^ 4 +
      1179762030338890870504206316 * u ^ 6 * v ^ 3 +
      559141234180111741318001284 * u ^ 7 * v ^ 2 +
      153661183493570261275025651 * u ^ 8 * v +
      18671154130731804319892709 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1000000000000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_second_even_4 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ selfWDA false r - 0.705 * 11.02 - 26 -
      0 * ((162 * (1 - r ^ 2)) - 1.63 * 11.02) := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      14284032331049029 * v ^ 9 +
      416179774400642451 * u * v ^ 8 +
      2835074046420200664 * u ^ 2 * v ^ 7 +
      9393700889641789456 * u ^ 3 * v ^ 6 +
      18331988003716472394 * u ^ 4 * v ^ 5 +
      22649223678993449454 * u ^ 5 * v ^ 4 +
      18029649519132698576 * u ^ 6 * v ^ 3 +
      9005719631629271464 * u ^ 7 * v ^ 2 +
      2577014320386913481 * u ^ 8 * v +
      323185947322181319 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 32000)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_second_even_5 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ selfWDA false r - 0.705 * 11.02 - 26 -
      0.10 * ((162 * (1 - r ^ 2)) - 1.63 * 11.02) := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      33237254987299029 * v ^ 9 +
      736735340806892451 * u * v ^ 8 +
      4720366624545200664 * u ^ 2 * v ^ 7 +
      15207263780266789456 * u ^ 3 * v ^ 6 +
      29185226870903972394 * u ^ 4 * v ^ 5 +
      35646431296180949454 * u ^ 5 * v ^ 4 +
      28131149909757698576 * u ^ 6 * v ^ 3 +
      13953824709754271464 * u ^ 7 * v ^ 2 +
      3969554261793163481 * u ^ 8 * v +
      495279794978431319 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 32000)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.948, 0.988] in even parity. -/
theorem self_wd_second_even (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    selfWDTest false r 11.02 (162 * (1 - r ^ 2)) 0 11.26 26 := by
  refine ⟨wd_second_even_0 r hl hr, wd_second_even_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_second_even_2 r hl hr
    · exact wd_second_even_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_second_even_4 r hl hr
    · exact wd_second_even_5 r hl hr

private theorem wd_second_odd_0 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ selfWDK true r - 0.414 * (selfWDA true r + 11.02) := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      250661714227711429557 * v ^ 9 +
      2252373198984274356283 * u * v ^ 8 +
      8993040317562880212512 * u ^ 2 * v ^ 7 +
      20940305275695198759448 * u ^ 3 * v ^ 6 +
      31337504399202149871602 * u ^ 4 * v ^ 5 +
      31256605958710392688582 * u ^ 5 * v ^ 4 +
      20778389388984604658408 * u ^ 6 * v ^ 3 +
      8877216080737179118912 * u ^ 7 * v ^ 2 +
      2211745428407188712273 * u ^ 8 * v +
      244840734257489961127 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 4000000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_second_odd_1 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ 1.568 * selfWDA true r - selfWDK true r := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      55229764997123864501 * v ^ 9 +
      503445136142083002619 * u * v ^ 8 +
      2039792228194656374816 * u ^ 2 * v ^ 7 +
      4821408408281994013464 * u ^ 3 * v ^ 6 +
      7326791776426785779186 * u ^ 4 * v ^ 5 +
      7423351623432533856326 * u ^ 5 * v ^ 4 +
      5014556272731301312744 * u ^ 6 * v ^ 3 +
      2177795237644037310016 * u ^ 7 * v ^ 2 +
      551767325182295908689 * u ^ 8 * v +
      62136962031515057511 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 250000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_second_odd_2 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 0 + 9 +
        0 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1335957086919637782304279 * v ^ 9 +
      11167833748812708775007541 * u * v ^ 8 +
      41135885748804010552818884 * u ^ 2 * v ^ 7 +
      87462411856969706113442476 * u ^ 3 * v ^ 6 +
      117988372266653533857181434 * u ^ 4 * v ^ 5 +
      104343892496659717559942254 * u ^ 5 * v ^ 4 +
      60162377330205878829006116 * u ^ 6 * v ^ 3 +
      21620032700846311249481484 * u ^ 7 * v ^ 2 +
      4328969172771054036050951 * u ^ 8 * v +
      357390802065248359487909 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 100000000000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_second_odd_3 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 0 + 9 +
        0.10 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      18932673646268957949398873 * v ^ 9 +
      173412248540502311048688717 * u * v ^ 8 +
      706219476707598356132311508 * u ^ 2 * v ^ 7 +
      1678364586914304065024945812 * u ^ 3 * v ^ 6 +
      2565147918097046476082623358 * u ^ 4 * v ^ 5 +
      2614611938782540116242280198 * u ^ 5 * v ^ 4 +
      1777319958844334906535963492 * u ^ 6 * v ^ 3 +
      776940924062784727359872708 * u ^ 7 * v ^ 2 +
      198185246277424445436273137 * u ^ 8 * v +
      22475575272540296460782933 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 500000000000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_second_odd_4 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ selfWDA true r - 0.705 * 11.02 - 60 -
      0 * ((162 * (1 - r ^ 2)) - 1.63 * 11.02) := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      18424545241845449 * v ^ 9 +
      336451391790756431 * u * v ^ 8 +
      2038586259792094384 * u ^ 2 * v ^ 7 +
      6397664671969903336 * u ^ 3 * v ^ 6 +
      12095479867088421514 * u ^ 4 * v ^ 5 +
      14632844011976137374 * u ^ 5 * v ^ 4 +
      11472967868639440056 * u ^ 6 * v ^ 3 +
      5664624239626399184 * u ^ 7 * v ^ 2 +
      1605996026221121861 * u ^ 8 * v +
      199870251619726939 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 8000)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_second_odd_5 (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    0 ≤ selfWDA true r - 0.705 * 11.02 - 60 -
      0.10 * ((162 * (1 - r ^ 2)) - 1.63 * 11.02) := by
  let u := r - 0.948
  let v := 0.988 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      23162850905907949 * v ^ 9 +
      416590283392318931 * u * v ^ 8 +
      2509909404323344384 * u ^ 2 * v ^ 7 +
      7851055394626153336 * u ^ 3 * v ^ 6 +
      14808789583885296514 * u ^ 4 * v ^ 5 +
      17882145916273012374 * u ^ 5 * v ^ 4 +
      13998342966295690056 * u ^ 6 * v ^ 3 +
      6901650509157649184 * u ^ 7 * v ^ 2 +
      1954131011572684361 * u ^ 8 * v +
      242893713533789439 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 8000)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.948, 0.988] in odd parity. -/
theorem self_wd_second_odd (r : ℝ) (hl : 0.948 ≤ r) (hr : r ≤ 0.988) :
    selfWDTest true r 11.02 (162 * (1 - r ^ 2)) 0 9 60 := by
  refine ⟨wd_second_odd_0 r hl hr, wd_second_odd_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_second_odd_2 r hl hr
    · exact wd_second_odd_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_second_odd_4 r hl hr
    · exact wd_second_odd_5 r hl hr

end HarmonicMap
