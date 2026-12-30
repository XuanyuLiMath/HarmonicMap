module

public import HarmonicMap.Defs.SelfWD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-nine certificates for (WJ3) on the radius interval [0.547, 0.708]

III.4E.3 of `main.tex`. The integer coefficients include the
binomial factors and the inverse ninth power of the interval
length, after clearing a common positive denominator.
-/

public section

namespace HarmonicMap

private theorem wd_fifth_even_0 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ selfWDK false r - 0.414 * (selfWDA false r + 14.68) := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      6232502039025656184397567000 * v ^ 9 +
      60303912914524819599399050000 * u * v ^ 8 +
      257954206763157143889656071000 * u ^ 2 * v ^ 7 +
      640666575110459255958448940000 * u ^ 3 * v ^ 6 +
      1018675758792136504541341552000 * u ^ 4 * v ^ 5 +
      1075796994993634562075473088000 * u ^ 5 * v ^ 4 +
      754853430032606645841399040000 * u ^ 6 * v ^ 3 +
      339436127679399207747298304000 * u ^ 7 * v ^ 2 +
      88779939560457383224299520000 * u ^ 8 * v +
      10292226489365488300474368000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 72683006647681947041)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_fifth_even_1 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ 1.568 * selfWDA false r - selfWDK false r := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      9791525224173360151846896000 * v ^ 9 +
      88778102198128219488266400000 * u * v ^ 8 +
      358135253225530430872027248000 * u ^ 2 * v ^ 7 +
      843774840547825813181526720000 * u ^ 3 * v ^ 6 +
      1279685175975676234007672576000 * u ^ 4 * v ^ 5 +
      1295808832101403397743135744000 * u ^ 5 * v ^ 4 +
      876232800649451157779435520000 * u ^ 6 * v ^ 3 +
      381622953716671599643082752000 * u ^ 7 * v ^ 2 +
      97160315287929524406517760000 * u ^ 8 * v +
      11020341798731677161488384000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 72683006647681947041)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_fifth_even_2 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 0 + 4.8 +
        0 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      2642626009381575817102005019589 * v ^ 9 +
      23127783206757030067728489226364 * u * v ^ 8 +
      89929387600557559924663274822784 * u ^ 2 * v ^ 7 +
      203985001765937556310234575033344 * u ^ 3 * v ^ 6 +
      297584395966818622359327550810624 * u ^ 4 * v ^ 5 +
      289699516101023705744011248654336 * u ^ 5 * v ^ 4 +
      188300438140715710348804232052736 * u ^ 6 * v ^ 3 +
      78846842978332254557887614550016 * u ^ 7 * v ^ 2 +
      19311380992067269646906485702656 * u ^ 8 * v +
      2109084524262240231740612018176 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 29073202659072778816400)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_fifth_even_3 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 0 + 4.8 +
        0.10 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      2912337898057211033686754513359 * v ^ 9 +
      22672284842218214762723771395884 * u * v ^ 8 +
      76878981345727257292138801467904 * u ^ 2 * v ^ 7 +
      148461287365072361776688700939264 * u ^ 3 * v ^ 6 +
      179086623750015848313378991506944 * u ^ 4 * v ^ 5 +
      139176119283027943779420888610816 * u ^ 5 * v ^ 4 +
      69311249729509235064968163721216 * u ^ 6 * v ^ 3 +
      21302718712551149174500057808896 * u ^ 7 * v ^ 2 +
      3725132828326523583677756276736 * u ^ 8 * v +
      301915092704173374733549305856 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 72683006647681947041000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_fifth_even_4 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ selfWDA false r - 0.705 * 14.68 - 0 -
      0 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1257531525525998556108500000 * v ^ 9 +
      11920132051578737198275000000 * u * v ^ 8 +
      50126851496495119430760500000 * u ^ 2 * v ^ 7 +
      122768464627170719130970000000 * u ^ 3 * v ^ 6 +
      193028509181457382835976000000 * u ^ 4 * v ^ 5 +
      202095715461133691485344000000 * u ^ 5 * v ^ 4 +
      140922068863834835803520000000 * u ^ 6 * v ^ 3 +
      63121357736577222999552000000 * u ^ 7 * v ^ 2 +
      16482924789352179701760000000 * u ^ 8 * v +
      1912215980205145513984000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 10383286663954563863)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_fifth_even_5 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ selfWDA false r - 0.705 * 14.68 - 0 -
      0.10 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      3627017878681989892759500000 * v ^ 9 +
      38761846361051160387925000000 * u * v ^ 8 +
      180060584075465836015323500000 * u ^ 2 * v ^ 7 +
      479842766390195033916790000000 * u ^ 3 * v ^ 6 +
      811465737470201679851832000000 * u ^ 4 * v ^ 5 +
      905486897427935840397408000000 * u ^ 5 * v ^ 4 +
      668019428046843850624640000000 * u ^ 6 * v ^ 3 +
      314666007756040560996864000000 * u ^ 7 * v ^ 2 +
      85976753525465257912320000000 * u ^ 8 * v +
      10392003061436018597888000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 72683006647681947041)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.547, 0.708] in even parity. -/
theorem self_wd_fifth_even (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    selfWDTest false r 14.68 (108 * (1 - r ^ 2)) 0 4.8 0 := by
  refine ⟨wd_fifth_even_0 r hl hr, wd_fifth_even_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_fifth_even_2 r hl hr
    · exact wd_fifth_even_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_fifth_even_4 r hl hr
    · exact wd_fifth_even_5 r hl hr

private theorem wd_fifth_odd_0 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ selfWDK true r - 0.414 * (selfWDA true r + 14.68) := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      8628194593339949433443908000 * v ^ 9 +
      82137665276637480378522200000 * u * v ^ 8 +
      346103631200833810960605604000 * u ^ 2 * v ^ 7 +
      847537695012938876122260560000 * u ^ 3 * v ^ 6 +
      1329588722371383703867546048000 * u ^ 4 * v ^ 5 +
      1386019047058119853251821312000 * u ^ 5 * v ^ 4 +
      960256516749084506723752960000 * u ^ 6 * v ^ 3 +
      426413692285000971542736896000 * u ^ 7 * v ^ 2 +
      110138733243146194720276480000 * u ^ 8 * v +
      12607698525090984410284032000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 72683006647681947041)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_fifth_odd_1 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ 1.568 * selfWDA true r - selfWDK true r := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      23588926371118259150627904000 * v ^ 9 +
      218654228517469639532553600000 * u * v ^ 8 +
      901481877577518319840025152000 * u ^ 2 * v ^ 7 +
      2169908763236018942609409280000 * u ^ 3 * v ^ 6 +
      3360833130342198918685236224000 * u ^ 4 * v ^ 5 +
      3473816905441710314253971456000 * u ^ 5 * v ^ 4 +
      2396413477046945636369940480000 * u ^ 6 * v ^ 3 +
      1064041259751493904881614848000 * u ^ 7 * v ^ 2 +
      275956985591175764924170240000 * u ^ 8 * v +
      31853239982264097692450816000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 72683006647681947041)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_fifth_odd_2 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 0 + 22.8 +
        0 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      727456670047523636635767966059 * v ^ 9 +
      6261568612584624037840980206084 * u * v ^ 8 +
      23811547497487422618686443459104 * u ^ 2 * v ^ 7 +
      52456759943578381031207684238464 * u ^ 3 * v ^ 6 +
      73684300622867814996315599110144 * u ^ 4 * v ^ 5 +
      68322907252175910689200471535616 * u ^ 5 * v ^ 4 +
      41720988261500811890256878166016 * u ^ 6 * v ^ 3 +
      16124129812398707962649747357696 * u ^ 7 * v ^ 2 +
      3560585843860317879537139777536 * u ^ 8 * v +
      339513244281355488563481542656 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 7268300664768194704100)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_fifth_odd_3 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 0 + 22.8 +
        0.10 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1119641011731405420017203725679 * v ^ 9 +
      9056426182913788055211460513954 * u * v ^ 8 +
      32010432656990106257705153261824 * u ^ 2 * v ^ 7 +
      64608387745104855148853572185984 * u ^ 3 * v ^ 6 +
      81531525148803381963263580440064 * u ^ 4 * v ^ 5 +
      66022330641296059861339393002496 * u ^ 5 * v ^ 4 +
      33686714751732799032298205904896 * u ^ 6 * v ^ 3 +
      10061816476705792598902282878976 * u ^ 7 * v ^ 2 +
      1447122345415529845207002710016 * u ^ 8 * v +
      46474809561442449619014516736 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 18170751661920486760250)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_fifth_odd_4 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ selfWDA true r - 0.705 * 14.68 - 0 -
      0 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      22834864267294808131778000000 * v ^ 9 +
      214905290636141351742700000000 * u * v ^ 8 +
      898111572944845867244914000000 * u ^ 2 * v ^ 7 +
      2187806499002563101153960000000 * u ^ 3 * v ^ 6 +
      3424042647412116657324768000000 * u ^ 4 * v ^ 5 +
      3570848626429662190212992000000 * u ^ 5 * v ^ 4 +
      2481761035871776553807360000000 * u ^ 6 * v ^ 3 +
      1108570362596616010766336000000 * u ^ 7 * v ^ 2 +
      288825416320902911303680000000 * u ^ 8 * v +
      33444758151954143936512000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 72683006647681947041)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_fifth_odd_5 (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    0 ≤ selfWDA true r - 0.705 * 14.68 - 0 -
      0.10 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.547
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      17659161467294808131778000000 * v ^ 9 +
      170226212636141351742700000000 * u * v ^ 8 +
      727284196544845867244914000000 * u ^ 2 * v ^ 7 +
      1808270013002563101153960000000 * u ^ 3 * v ^ 6 +
      2884308820612116657324768000000 * u ^ 4 * v ^ 5 +
      3061665515629662190212992000000 * u ^ 5 * v ^ 4 +
      2163325981871776553807360000000 * u ^ 6 * v ^ 3 +
      981386866196616010766336000000 * u ^ 7 * v ^ 2 +
      259421696320902911303680000000 * u ^ 8 * v +
      30451249351954143936512000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 72683006647681947041)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.547, 0.708] in odd parity. -/
theorem self_wd_fifth_odd (r : ℝ) (hl : 0.547 ≤ r) (hr : r ≤ 0.708) :
    selfWDTest true r 14.68 (108 * (1 - r ^ 2)) 0 22.8 0 := by
  refine ⟨wd_fifth_odd_0 r hl hr, wd_fifth_odd_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_fifth_odd_2 r hl hr
    · exact wd_fifth_odd_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_fifth_odd_4 r hl hr
    · exact wd_fifth_odd_5 r hl hr

end HarmonicMap
