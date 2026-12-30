module

public import HarmonicMap.Defs.SelfWD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-nine certificates for (WJ3) on the radius interval [0.987, 1]

III.4E.3 of `main.tex`. The integer coefficients include the
binomial factors and the inverse ninth power of the interval
length, after clearing a common positive denominator.
-/

public section

namespace HarmonicMap

private theorem wd_first_even_0 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ selfWDK false r - 0.414 * (selfWDA false r + 11.02) := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1300638490142533232702019000 * v ^ 9 +
      11714728713786340999163038000 * u * v ^ 8 +
      46894177794369076590220019000 * u ^ 2 * v ^ 7 +
      109500459418470503113759000000 * u ^ 3 * v ^ 6 +
      164369380850922474290000000000 * u ^ 4 * v ^ 5 +
      164485675571833240000000000000 * u ^ 5 * v ^ 4 +
      109733034144656000000000000000 * u ^ 6 * v ^ 3 +
      47060281576000000000000000000 * u ^ 7 * v ^ 2 +
      11772854000000000000000000000 * u ^ 8 * v +
      1308940000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 815730721)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_first_even_1 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ 1.568 * selfWDA false r - selfWDK false r := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      20475980620614982088410736000 * v ^ 9 +
      185182324971447403558117472000 * u * v ^ 8 +
      744356102414446238611002736000 * u ^ 2 * v ^ 7 +
      1745370695299268754901296000000 * u ^ 3 * v ^ 6 +
      2630982670760377497760000000000 * u ^ 4 * v ^ 5 +
      2644027319091186560000000000000 * u ^ 5 * v ^ 4 +
      1771460716510464000000000000000 * u ^ 6 * v ^ 3 +
      762992866944000000000000000000 * u ^ 7 * v ^ 2 +
      191705736000000000000000000000 * u ^ 8 * v +
      21408000000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 10604499373)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_first_even_2 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 0 + 11.26 +
        0 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      13276843848554580946448013709 * v ^ 9 +
      107697708978527658227505663000 * u * v ^ 8 +
      383005271723525340820105000000 * u ^ 2 * v ^ 7 +
      780588378692495410101000000000 * u ^ 3 * v ^ 6 +
      998603641697339166000000000000 * u ^ 4 * v ^ 5 +
      823419656309996000000000000000 * u ^ 5 * v ^ 4 +
      430042090611600000000000000000 * u ^ 6 * v ^ 3 +
      132360303900000000000000000000 * u ^ 7 * v ^ 2 +
      19838200000000000000000000000 * u ^ 8 * v +
      700000000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 4241799749200)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_first_even_3 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 0 + 11.26 +
        0.10 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      4800624970471304634232513119079 * v ^ 9 +
      44422124912853005962263366828000 * u * v ^ 8 +
      182610059310418931081771505000000 * u ^ 2 * v ^ 7 +
      437704227786764262612381000000000 * u ^ 3 * v ^ 6 +
      674174373332745209896000000000000 * u ^ 4 * v ^ 5 +
      691990528068936177000000000000000 * u ^ 5 * v ^ 4 +
      473337356418418000000000000000000 * u ^ 6 * v ^ 3 +
      208063464263500000000000000000000 * u ^ 7 * v ^ 2 +
      53331431000000000000000000000000 * u ^ 8 * v +
      6073500000000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 10604499373000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_first_even_4 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ selfWDA false r - 0.705 * 11.02 - 28 -
      0 * ((162 * (1 - r ^ 2)) - 1.63 * 11.02) := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      579739681514656944139500000 * v ^ 9 +
      6097439905259823697779000000 * u * v ^ 8 +
      27929812254111121563139500000 * u ^ 2 * v ^ 7 +
      73478951593921399809500000000 * u ^ 3 * v ^ 6 +
      122757093086975445000000000000 * u ^ 4 * v ^ 5 +
      135371026971420000000000000000 * u ^ 5 * v ^ 4 +
      98707281448000000000000000000 * u ^ 6 * v ^ 3 +
      45950708000000000000000000000 * u ^ 7 * v ^ 2 +
      12405100000000000000000000000 * u ^ 8 * v +
      1480900000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 10604499373)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_first_even_5 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ selfWDA false r - 0.705 * 11.02 - 28 -
      0.10 * ((162 * (1 - r ^ 2)) - 1.63 * 11.02) := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1957537481514656944139500000 * v ^ 9 +
      18913344505259823697779000000 * u * v ^ 8 +
      80859066054111121563139500000 * u ^ 2 * v ^ 7 +
      200873414593921399809500000000 * u ^ 3 * v ^ 6 +
      319697676086975445000000000000 * u ^ 4 * v ^ 5 +
      338170080771420000000000000000 * u ^ 5 * v ^ 4 +
      237818686048000000000000000000 * u ^ 6 * v ^ 3 +
      107249205800000000000000000000 * u ^ 7 * v ^ 2 +
      28150240000000000000000000000 * u ^ 8 * v +
      3277160000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 10604499373)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.987, 1] in even parity. -/
theorem self_wd_first_even (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    selfWDTest false r 11.02 (162 * (1 - r ^ 2)) 0 11.26 28 := by
  refine ⟨wd_first_even_0 r hl hr, wd_first_even_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_first_even_2 r hl hr
    · exact wd_first_even_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_first_even_4 r hl hr
    · exact wd_first_even_5 r hl hr

private theorem wd_first_odd_0 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ selfWDK true r - 0.414 * (selfWDA true r + 11.02) := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      16059181051013913686424228000 * v ^ 9 +
      144361064135643961565956456000 * u * v ^ 8 +
      576740887671819248446640228000 * u ^ 2 * v ^ 7 +
      1344047341089198956941108000000 * u ^ 3 * v ^ 6 +
      2013488181565912446374000000000 * u ^ 4 * v ^ 5 +
      2010844182917368690000000000000 * u ^ 5 * v ^ 4 +
      1338759052591466000000000000000 * u ^ 6 * v ^ 3 +
      572963122738000000000000000000 * u ^ 7 * v ^ 2 +
      143038628000000000000000000000 * u ^ 8 * v +
      15870220000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 10604499373)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_first_odd_1 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ 1.568 * selfWDA true r - selfWDK true r := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      64960012251232326907456064000 * v ^ 9 +
      587174212742295333972416128000 * u * v ^ 8 +
      2358898054808182170134464064000 * u ^ 2 * v ^ 7 +
      5528050535778106365981504000000 * u ^ 3 * v ^ 6 +
      8328238445083693922912000000000 * u ^ 4 * v ^ 5 +
      8364632758805714720000000000000 * u ^ 5 * v ^ 4 +
      5600840266127008000000000000000 * u ^ 6 * v ^ 3 +
      2410892294944000000000000000000 * u ^ 7 * v ^ 2 +
      605373024000000000000000000000 * u ^ 8 * v +
      67560000000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 10604499373)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_first_odd_2 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 0 + 9 +
        0 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      100954606905595145846157887779 * v ^ 9 +
      814432582636193000163264153000 * u * v ^ 8 +
      2877087662004006031758309500000 * u ^ 2 * v ^ 7 +
      5815576836934719733955500000000 * u ^ 3 * v ^ 6 +
      7362562188534114561000000000000 * u ^ 4 * v ^ 5 +
      5987226219507703000000000000000 * u ^ 5 * v ^ 4 +
      3064789208609900000000000000000 * u ^ 6 * v ^ 3 +
      912074076975000000000000000000 * u ^ 7 * v ^ 2 +
      126591050000000000000000000000 * u ^ 8 * v +
      2675000000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 1060449937300)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_first_odd_3 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 0 + 9 +
        0.10 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      2932547760493484138212286326999 * v ^ 9 +
      26566134954017847790082010336750 * u * v ^ 8 +
      106965356403329361530249182000000 * u ^ 2 * v ^ 7 +
      251239853564038089698258000000000 * u ^ 3 * v ^ 6 +
      379369176935790560078500000000000 * u ^ 4 * v ^ 5 +
      381907126366530968250000000000000 * u ^ 5 * v ^ 4 +
      256315878815848500000000000000000 * u ^ 6 * v ^ 3 +
      110591269280875000000000000000000 * u ^ 7 * v ^ 2 +
      27835299250000000000000000000000 * u ^ 8 * v +
      3113875000000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 2651124843250)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_first_odd_4 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ selfWDA true r - 0.705 * 11.02 - 66 -
      0 * ((162 * (1 - r ^ 2)) - 1.63 * 11.02) := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      391622099000208486898000000 * v ^ 9 +
      5571858126463860951796000000 * u * v ^ 8 +
      30517792097054955442898000000 * u ^ 2 * v ^ 7 +
      90509462103384161978000000000 * u ^ 3 * v ^ 6 +
      164862816507457859000000000000 * u ^ 4 * v ^ 5 +
      194109190054665000000000000000 * u ^ 5 * v ^ 4 +
      149002912581000000000000000000 * u ^ 6 * v ^ 3 +
      72299833000000000000000000000 * u ^ 7 * v ^ 2 +
      20196100000000000000000000000 * u ^ 8 * v +
      2480900000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 10604499373)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_first_odd_5 (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    0 ≤ selfWDA true r - 0.705 * 11.02 - 66 -
      0.10 * ((162 * (1 - r ^ 2)) - 1.63 * 11.02) := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1769419899000208486898000000 * v ^ 9 +
      18387762726463860951796000000 * u * v ^ 8 +
      83447045897054955442898000000 * u ^ 2 * v ^ 7 +
      217903925103384161978000000000 * u ^ 3 * v ^ 6 +
      361803399507457859000000000000 * u ^ 4 * v ^ 5 +
      396908243854665000000000000000 * u ^ 5 * v ^ 4 +
      288114317181000000000000000000 * u ^ 6 * v ^ 3 +
      133598330800000000000000000000 * u ^ 7 * v ^ 2 +
      35941240000000000000000000000 * u ^ 8 * v +
      4277160000000000000000000000 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 10604499373)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.987, 1] in odd parity. -/
theorem self_wd_first_odd (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    selfWDTest true r 11.02 (162 * (1 - r ^ 2)) 0 9 66 := by
  refine ⟨wd_first_odd_0 r hl hr, wd_first_odd_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_first_odd_2 r hl hr
    · exact wd_first_odd_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_first_odd_4 r hl hr
    · exact wd_first_odd_5 r hl hr

end HarmonicMap
