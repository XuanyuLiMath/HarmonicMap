module

public import HarmonicMap.Defs.SelfWD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-nine certificates for (WJ3) on the radius interval [0.707, 0.775]

III.4E.3 of `main.tex`. The integer coefficients include the
binomial factors and the inverse ninth power of the interval
length, after clearing a common positive denominator.
-/

public section

namespace HarmonicMap

private theorem wd_fourth_even_0 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ selfWDK false r - 0.414 * (selfWDA false r + 14.68) := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1283537740882361472895835875 * v ^ 9 +
      11755290952641548843190412375 * u * v ^ 8 +
      47828691265833003708662301500 * u ^ 2 * v ^ 7 +
      113469002568638795655635537500 * u ^ 3 * v ^ 6 +
      172981953735101519680138906250 * u ^ 4 * v ^ 5 +
      175734308095559852971269531250 * u ^ 5 * v ^ 4 +
      118972675049066706573242187500 * u ^ 6 * v ^ 3 +
      51758403973307541791992187500 * u ^ 7 * v ^ 2 +
      13129911010339662811279296875 * u ^ 8 * v +
      1479763211075514984130859375 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 3885887537053696)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_fourth_even_1 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ 1.568 * selfWDA false r - selfWDK false r := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      85998588812870955691323875 * v ^ 9 +
      780617943275672012964588375 * u * v ^ 8 +
      3150480370648226175244189500 * u ^ 2 * v ^ 7 +
      7420145183027531463158737500 * u ^ 3 * v ^ 6 +
      11239585616449398723058906250 * u ^ 4 * v ^ 5 +
      11355130659142836736269531250 * u ^ 5 * v ^ 4 +
      7651480562056673323242187500 * u ^ 6 * v ^ 3 +
      3316070720086620541992187500 * u ^ 7 * v ^ 2 +
      838759058844717498779296875 * u ^ 8 * v +
      94339691279225921630859375 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 242867971065856)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_fourth_even_2 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 0 + 4.8 +
        0 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      2111142749445075013759884210469 * v ^ 9 +
      18859585794739748034655414234825 * u * v ^ 8 +
      74925762842629771968668722172500 * u ^ 2 * v ^ 7 +
      173753367929704373316629963312500 * u ^ 3 * v ^ 6 +
      259211626861593131180104833593750 * u ^ 4 * v ^ 5 +
      257992216774702995825673261718750 * u ^ 5 * v ^ 4 +
      171319065964294412063360351562500 * u ^ 6 * v ^ 3 +
      73193403118658460474047851562500 * u ^ 7 * v ^ 2 +
      18256610422678089303741455078125 * u ^ 8 * v +
      2025635222777919223785400390625 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 12434840118571827200)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_fourth_even_3 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ selfWDCleared false r -
      r ^ 2 * (0.705 * selfWDA false r + 0.716 * selfWDK false r + 0 + 4.8 +
        0.10 * (selfWDL false r - 1.63 * selfWDA false r)) := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      308266570157257577802375142639 * v ^ 9 +
      2336307895718117122524979622075 * u * v ^ 8 +
      8012882636447006237423752597500 * u ^ 2 * v ^ 7 +
      16632930279334561038366843937500 * u ^ 3 * v ^ 6 +
      23521867044460996291190700781250 * u ^ 4 * v ^ 5 +
      23866340719728370911650410156250 * u ^ 5 * v ^ 4 +
      17393253623508711789268554687500 * u ^ 6 * v ^ 3 +
      8657943384322553682299804687500 * u ^ 7 * v ^ 2 +
      2615620801321614805755615234375 * u ^ 8 * v +
      358368396682464092254638671875 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 31087100296429568000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_fourth_even_4 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ selfWDA false r - 0.705 * 14.68 - 0 -
      0 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      417310271206303458396234375 * v ^ 9 +
      3822850843815489828991296875 * u * v ^ 8 +
      15563427858796495345010687500 * u ^ 2 * v ^ 7 +
      36958753400580437406017187500 * u ^ 3 * v ^ 6 +
      56419138626146425313925781250 * u ^ 4 * v ^ 5 +
      57415905316690910041503906250 * u ^ 5 * v ^ 4 +
      38952912530756819702148437500 * u ^ 6 * v ^ 3 +
      16988722117567909545898437500 * u ^ 7 * v ^ 2 +
      4322174480471218109130859375 * u ^ 8 * v +
      488732088722515106201171875 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 971471884263424)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_fourth_even_5 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ selfWDA false r - 0.705 * 14.68 - 0 -
      0.10 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      19016797570959026964484375 * v ^ 9 +
      177004690077381754646546875 * u * v ^ 8 +
      731747600517440902647687500 * u ^ 2 * v ^ 7 +
      1763543420622378670942187500 * u ^ 3 * v ^ 6 +
      2730710014773319136113281250 * u ^ 4 * v ^ 5 +
      2817353149511230002441406250 * u ^ 5 * v ^ 4 +
      1936866498868048217773437500 * u ^ 6 * v ^ 3 +
      855602439268700561523437500 * u ^ 7 * v ^ 2 +
      220381568704189300537109375 * u ^ 8 * v +
      25218780954265594482421875 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 57145404956672)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.707, 0.775] in even parity. -/
theorem self_wd_fourth_even (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    selfWDTest false r 14.68 (108 * (1 - r ^ 2)) 0 4.8 0 := by
  refine ⟨wd_fourth_even_0 r hl hr, wd_fourth_even_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_fourth_even_2 r hl hr
    · exact wd_fourth_even_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_fourth_even_4 r hl hr
    · exact wd_fourth_even_5 r hl hr

private theorem wd_fourth_odd_0 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ selfWDK true r - 0.414 * (selfWDA true r + 14.68) := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      393343134624528265913462125 * v ^ 9 +
      3584181364795773398039133625 * u * v ^ 8 +
      14508552881423826201595146500 * u ^ 2 * v ^ 7 +
      34243149678812044816896662500 * u ^ 3 * v ^ 6 +
      51932177743616275488618593750 * u ^ 4 * v ^ 5 +
      52481532421119280335917968750 * u ^ 5 * v ^ 4 +
      35341328056842744004882812500 * u ^ 6 * v ^ 3 +
      15292207039374473286132812500 * u ^ 7 * v ^ 2 +
      3858061484267376739501953125 * u ^ 8 * v +
      432392796673178863525390625 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 971471884263424)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_fourth_odd_1 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ 1.568 * selfWDA true r - selfWDK true r := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      62083519762792825943190125 * v ^ 9 +
      567564923007280693217789625 * u * v ^ 8 +
      2306588587247500077883274500 * u ^ 2 * v ^ 7 +
      5469428137624201951555862500 * u ^ 3 * v ^ 6 +
      8339328097525615947138593750 * u ^ 4 * v ^ 5 +
      8478798185942779050917968750 * u ^ 5 * v ^ 4 +
      5748494004660413254882812500 * u ^ 6 * v ^ 3 +
      2506101008795414536132812500 * u ^ 7 * v ^ 2 +
      637488680958447052001953125 * u ^ 8 * v +
      72090634785092926025390625 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 60716992766464)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, u, v]
  ring

private theorem wd_fourth_odd_2 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 0 + 9 +
        0 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1032435983133949431520367779339 * v ^ 9 +
      9212058805568873656909795169575 * u * v ^ 8 +
      36510621504553379621250156347500 * u ^ 2 * v ^ 7 +
      84359133115796372489589887687500 * u ^ 3 * v ^ 6 +
      125219776630379055631114528906250 * u ^ 4 * v ^ 5 +
      123826424645177717348707050781250 * u ^ 5 * v ^ 4 +
      81569510841180130891124023437500 * u ^ 6 * v ^ 3 +
      34513854595446691072436523437500 * u ^ 7 * v ^ 2 +
      8510986854188125410614013671875 * u ^ 8 * v +
      931860651431836574554443359375 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 3108710029642956800)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_fourth_odd_3 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ selfWDCleared true r -
      r ^ 2 * (0.705 * selfWDA true r + 0.716 * selfWDK true r + 0 + 9 +
        0.10 * (selfWDL true r - 1.63 * selfWDA true r)) := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      1777350287931227325110869409359 * v ^ 9 +
      15892509799658931148364891193075 * u * v ^ 8 +
      63199160892620437848638626397500 * u ^ 2 * v ^ 7 +
      146711073230696085417724296437500 * u ^ 3 * v ^ 6 +
      219119019057209681590416450781250 * u ^ 4 * v ^ 5 +
      218370081713287303970194941406250 * u ^ 5 * v ^ 4 +
      145224093730297121015127929687500 * u ^ 6 * v ^ 3 +
      62152597691142353593432617187500 * u ^ 7 * v ^ 2 +
      15534384698261632701263427734375 * u ^ 8 * v +
      1727746231510152538299560546875 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 7771775074107392000)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

private theorem wd_fourth_odd_4 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ selfWDA true r - 0.705 * 14.68 - 0 -
      0 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      260696861639777617202015625 * v ^ 9 +
      2386372507671634421473953125 * u * v ^ 8 +
      9708637722570153259906312500 * u ^ 2 * v ^ 7 +
      23040851371490311100907812500 * u ^ 3 * v ^ 6 +
      35152790810014326395761718750 * u ^ 4 * v ^ 5 +
      35755233637609130231933593750 * u ^ 5 * v ^ 4 +
      24246057664950033813476562500 * u ^ 6 * v ^ 3 +
      10569957675498506469726562500 * u ^ 7 * v ^ 2 +
      2688075334077671051025390625 * u ^ 8 * v +
      303843200982379913330078125 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 242867971065856)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

private theorem wd_fourth_odd_5 (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    0 ≤ selfWDA true r - 0.705 * 14.68 - 0 -
      0.10 * ((108 * (1 - r ^ 2)) - 1.63 * 14.68) := by
  let u := r - 0.707
  let v := 0.775 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 ≤
      237190683514777617202015625 * v ^ 9 +
      2182929729546634421473953125 * u * v ^ 8 +
      8927708060070153259906312500 * u ^ 2 * v ^ 7 +
      21296222558990311100907812500 * u ^ 3 * v ^ 6 +
      32653523716264326395761718750 * u ^ 4 * v ^ 5 +
      33375008193859130231933593750 * u ^ 5 * v ^ 4 +
      22739512152450033813476562500 * u ^ 6 * v ^ 3 +
      9959087512998506469726562500 * u ^ 7 * v ^ 2 +
      2544153380952671051025390625 * u ^ 8 * v +
      288839997857379913330078125 * u ^ 9 := by
    positivity
  apply nonneg_of_mul_nonneg_left _
    (by norm_num : (0 : ℝ) < 242867971065856)
  refine he.trans_eq ?_
  simp [selfWDA, u, v]
  ring

/-- The slope and endpoint tests on [0.707, 0.775] in odd parity. -/
theorem self_wd_fourth_odd (r : ℝ) (hl : 0.707 ≤ r) (hr : r ≤ 0.775) :
    selfWDTest true r 14.68 (108 * (1 - r ^ 2)) 0 9 0 := by
  refine ⟨wd_fourth_odd_0 r hl hr, wd_fourth_odd_1 r hl hr, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · exact wd_fourth_odd_2 r hl hr
    · exact wd_fourth_odd_3 r hl hr
  · rintro u (rfl | rfl)
    · exact wd_fourth_odd_4 r hl hr
    · exact wd_fourth_odd_5 r hl hr

end HarmonicMap
