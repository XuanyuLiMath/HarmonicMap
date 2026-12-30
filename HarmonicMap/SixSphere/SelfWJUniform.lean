module

public import HarmonicMap.Defs.SelfWJ
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radius bounds for the adjacent multiplier

III.4E.1 and III.4E.4 of `main.tex`. Each nonnegative
coefficient includes its binomial factor and the inverse
fourteenth power of the interval length. The certificate
is scaled by a common positive denominator.
-/

public section

namespace HarmonicMap

/-- Degree-14 coefficient certificate on the radius interval [0, 1]. -/
theorem self_wj_global (r : ℝ) (hl : 0 ≤ r) (hr : r ≤ 1) :
    selfWJA r ≤ 7061 := by
  let u := r - 0
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      11339980000 * v ^ 14 +
      81731907200000 * u * v ^ 13 +
      1397498260841225 * u ^ 2 * v ^ 12 +
      10341352463037250 * u ^ 3 * v ^ 11 +
      45228615432078493 * u ^ 4 * v ^ 10 +
      132480142499567680 * u ^ 5 * v ^ 9 +
      276436672188254201 * u ^ 6 * v ^ 8 +
      423607932316816138 * u ^ 7 * v ^ 7 +
      481788664950995745 * u ^ 8 * v ^ 6 +
      404479694342180384 * u ^ 9 * v ^ 5 +
      245080058402050624 * u ^ 10 * v ^ 4 +
      102329745823161272 * u ^ 11 * v ^ 3 +
      26926605663677220 * u ^ 12 * v ^ 2 +
      3673194576947072 * u ^ 13 * v +
      135667691032288 * u ^ 14 := by
    positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 38400000000)
  refine he.trans_eq ?_
  unfold selfWJA selfWJCoeffB selfWJCoeffV selfWJD u v
  ring

/-- Degree-14 coefficient certificate on the radius interval [0, 0.708]. -/
theorem self_wj_weight (r : ℝ) (hl : 0 ≤ r) (hr : r ≤ 0.708) :
    (11.26 + 0.0085 * selfWJA r) * r ^ 2 ≤ 11.953 := by
  let u := r - 0
  let v := 0.708 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      569963455200195312500000000000000000000000000000 * v ^ 14 +
      7979488372802734375000000000000000000000000000000 * u * v ^ 13 +
      50163026438939254879951477050781250000000000000000 * u ^ 2 * v ^ 12 +
      187328487709949167103767395019531250000000000000000 * u ^ 3 * v ^ 11 +
      462345024165790742076748025417327880859375000000000 * u ^ 4 * v ^ 10 +
      791873606657726576522433931636810302734375000000000 * u ^ 5 * v ^ 9 +
      958298215844448754888743784597801208496093750000000 * u ^ 6 * v ^ 8 +
      814305538085639722670186928724365234375000000000000 * u ^ 7 * v ^ 7 +
      468834484642636244288166954903310848266601562500000 * u ^ 8 * v ^ 6 +
      166986359045862960581687381048167048803710937500000 * u ^ 9 * v ^ 5 +
      28290396067868564275078750304758568541771484375000 * u ^ 10 * v ^ 4 +
      12245332632526140688940663529002368383593750000 * u ^ 11 * v ^ 3 +
      471292473031379502593724567888741281690169875000 * u ^ 12 * v ^ 2 +
      566379724819720906193477091624956534495183500000 * u ^ 13 * v +
      79701795503501205969553526331946895807438965859 * u ^ 14 := by
    positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 379171510544498480461047993822835200000000000)
  refine he.trans_eq ?_
  unfold selfWJA selfWJCoeffB selfWJCoeffV selfWJD u v
  ring

/-- Degree-14 coefficient certificate on the radius interval [0.987, 1]. -/
theorem self_wj_a_first (r : ℝ) (hl : 0.987 ≤ r) (hr : r ≤ 1) :
    selfWJA r ≤ 3528 := by
  let u := r - 0.987
  let v := 1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      10831450358873500149484744717740192116055725424329 * v ^ 14 +
      141490464987328860482053134995525538976993230852658 * u * v ^ 13 +
      853049880791816104064227720036234176587333369432329 * u ^ 2 * v ^ 12 +
      3142973297196444093005265203053399936964359948004000 * u ^ 3 * v ^ 11 +
      7895405066836673723623187559102926854917914084000000 * u ^ 4 * v ^ 10 +
      14280374247011658344660828038667520676103450000000000 * u ^ 5 * v ^ 9 +
      19132426271900711205537084296750412041423500000000000 * u ^ 6 * v ^ 8 +
      19224762528876121359481460218205617613000000000000000 * u ^ 7 * v ^ 7 +
      14488140745869049134115110324886750500000000000000000 * u ^ 8 * v ^ 6 +
      8087801776762088000769972914572000000000000000000000 * u ^ 9 * v ^ 5 +
      3250736000741976427751960864000000000000000000000000 * u ^ 10 * v ^ 4 +
      890849820965301701915476000000000000000000000000000 * u ^ 11 * v ^ 3 +
      149195915875932025074000000000000000000000000000000 * u ^ 12 * v ^ 2 +
      11533442092233760000000000000000000000000000000000 * u ^ 13 * v +
      245516144000000000000000000000000000000000000 * u ^ 14 := by
    positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 75597626605426348800)
  refine he.trans_eq ?_
  unfold selfWJA selfWJCoeffB selfWJCoeffV selfWJD u v
  ring

end HarmonicMap
