module

public import HarmonicMap.Defs.SelfOCThree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The Bernstein bounds for the odd quadratic

III.5E.1 of `main.tex`. In each difference the Bernstein
coefficients in (5E.1) are nonnegative on the full radius interval.
-/

public section

namespace HarmonicMap

private theorem block_0 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 2 * selfOCThreeB 0 r / 20 ≤ selfOCThreeCapB r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfOCThreeCapB r - (r ^ 2 * selfOCThreeB 0 r / 20) =
      ((1 - r) ^ 10 *
        (20702539966590000 * r ^ 2 * (1 - r) ^ 8 +
          38530040302620000 * r ^ 3 * (1 - r) ^ 7 +
          352452549224205800 * r ^ 4 * (1 - r) ^ 6 +
          519616384232652800 * r ^ 5 * (1 - r) ^ 5 +
          5447208281592748099 * r ^ 6 * (1 - r) ^ 4 +
          7136219479384297386 * r ^ 7 * (1 - r) ^ 3 +
          13587000565708687712 * r ^ 8 * (1 - r) ^ 2 +
          21558634228162586872 * r ^ 9 * (1 - r) +
          15438293323297876663 * r ^ 10) +
      r ^ 10 *
        (264099044225776518 * r * (1 - r) ^ 9 +
          13204485841872574094 * r ^ 2 * (1 - r) ^ 8 +
          8772615168281983200 * r ^ 3 * (1 - r) ^ 7 +
          1184160542565162904 * r ^ 4 * (1 - r) ^ 6 +
          903368378012184752 * r ^ 5 * (1 - r) ^ 5 +
          738707033040367184 * r ^ 6 * (1 - r) ^ 4 +
          152568690707371008 * r ^ 7 * (1 - r) ^ 3 +
          1677290803733297328 * r ^ 8 * (1 - r) ^ 2 +
          391122472159477472 * r ^ 9 * (1 - r) +
          20117204467440224 * r ^ 10)) /
        153600000000000 := by
    unfold selfOCThreeCapB
    norm_num [selfOCThreeB, selfOCThreeBlock]
    ring
  rw [he]
  positivity

private theorem block_1 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 2 * selfOCThreeB 1 r / 20 ≤ selfOCThreeCapB r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfOCThreeCapB r - (r ^ 2 * selfOCThreeB 1 r / 20) =
      ((1 - r) ^ 10 *
        (18782826981810000 * r ^ 2 * (1 - r) ^ 8 +
          45273016277508000 * r ^ 3 * (1 - r) ^ 7 +
          829205314406650200 * r ^ 4 * (1 - r) ^ 6 +
          5620871423351114880 * r ^ 5 * (1 - r) ^ 5 +
          35152805236084377781 * r ^ 6 * (1 - r) ^ 4 +
          121839160132021646054 * r ^ 7 * (1 - r) ^ 3 +
          332181406552986612744 * r ^ 8 * (1 - r) ^ 2 +
          685415898727933718440 * r ^ 9 * (1 - r) +
          1076725826295438869265 * r ^ 10) +
      r ^ 10 *
        (1314772358889348650122 * r * (1 - r) ^ 9 +
          1273619394141937094730 * r ^ 2 * (1 - r) ^ 8 +
          932778444749303288544 * r ^ 3 * (1 - r) ^ 7 +
          504116720411381409000 * r ^ 4 * (1 - r) ^ 6 +
          191876125322925723856 * r ^ 5 * (1 - r) ^ 5 +
          43845401277365616752 * r ^ 6 * (1 - r) ^ 4 +
          2219668494005679360 * r ^ 7 * (1 - r) ^ 3 +
          11964121133419216 * r ^ 8 * (1 - r) ^ 2 +
          96070659645984 * r ^ 9 * (1 - r) +
          35448111115552 * r ^ 10)) /
        153600000000000 := by
    unfold selfOCThreeCapB
    norm_num [selfOCThreeB, selfOCThreeBlock]
    ring
  rw [he]
  positivity

private theorem block_2 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 2 * selfOCThreeB 2 r / 20 ≤ selfOCThreeCapB r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfOCThreeCapB r - (r ^ 2 * selfOCThreeB 2 r / 20) =
      ((1 - r) ^ 10 *
        (102049804202350000 * r ^ 2 * (1 - r) ^ 8 +
          1669133898996840000 * r ^ 3 * (1 - r) ^ 7 +
          14008789476907157000 * r ^ 4 * (1 - r) ^ 6 +
          72089096194424779400 * r ^ 5 * (1 - r) ^ 5 +
          261663934579812741435 * r ^ 6 * (1 - r) ^ 4 +
          691820567760428071690 * r ^ 7 * (1 - r) ^ 3 +
          1404647919853666232187 * r ^ 8 * (1 - r) ^ 2 +
          2228726818872704813964 * r ^ 9 * (1 - r) +
          2793988994637714015441 * r ^ 10) +
      r ^ 10 *
        (2790730578260779629250 * r * (1 - r) ^ 9 +
          2238532071523655995953 * r ^ 2 * (1 - r) ^ 8 +
          1425299418989583135008 * r ^ 3 * (1 - r) ^ 7 +
          715130684805422616488 * r ^ 4 * (1 - r) ^ 6 +
          281316611936074289136 * r ^ 5 * (1 - r) ^ 5 +
          86010487457216745112 * r ^ 6 * (1 - r) ^ 4 +
          20516798781781311936 * r ^ 7 * (1 - r) ^ 3 +
          4790117304838267728 * r ^ 8 * (1 - r) ^ 2 +
          804737320547468832 * r ^ 9 * (1 - r) +
          65534971884217872 * r ^ 10)) /
        76800000000000 := by
    unfold selfOCThreeCapB
    norm_num [selfOCThreeB, selfOCThreeBlock]
    ring
  rw [he]
  positivity

private theorem block_3 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 2 * selfOCThreeB 3 r / 20 ≤ selfOCThreeCapB r := by
  have h := sub_nonneg.mpr hr'
  apply sub_nonneg.mp
  have he : selfOCThreeCapB r - (r ^ 2 * selfOCThreeB 3 r / 20) =
      ((1 - r) ^ 10 *
        (17731525447330000 * r ^ 2 * (1 - r) ^ 8 +
          289294533954120000 * r ^ 3 * (1 - r) ^ 7 +
          2451491575454124600 * r ^ 4 * (1 - r) ^ 6 +
          12676276537522589400 * r ^ 5 * (1 - r) ^ 5 +
          46179074383824094813 * r ^ 6 * (1 - r) ^ 4 +
          121965418867254392582 * r ^ 7 * (1 - r) ^ 3 +
          246955367140506184051 * r ^ 8 * (1 - r) ^ 2 +
          390336518939077048348 * r ^ 9 * (1 - r) +
          487659537007940198827 * r ^ 10) +
      r ^ 10 *
        (486984352640379578246 * r * (1 - r) ^ 9 +
          393454135433260027421 * r ^ 2 * (1 - r) ^ 8 +
          254836598556371057008 * r ^ 3 * (1 - r) ^ 7 +
          131805416640474612776 * r ^ 4 * (1 - r) ^ 6 +
          54240813549365419280 * r ^ 5 * (1 - r) ^ 5 +
          17504021670988054360 * r ^ 6 * (1 - r) ^ 4 +
          4361894948917133312 * r ^ 7 * (1 - r) ^ 3 +
          1005826459600644144 * r ^ 8 * (1 - r) ^ 2 +
          160342920607243616 * r ^ 9 * (1 - r) +
          12274135953310800 * r ^ 10)) /
        15360000000000 := by
    unfold selfOCThreeCapB
    norm_num [selfOCThreeB, selfOCThreeBlock]
    ring
  rw [he]
  positivity

/-- The first coefficient bound holds for all four transverse orders. -/
theorem self_oc_three_b (p : ℕ) (hp : p ≤ 3) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r ^ 2 * selfOCThreeB p r / 20 ≤ selfOCThreeCapB r := by
  interval_cases p
  · exact block_0 hr hr'
  · exact block_1 hr hr'
  · exact block_2 hr hr'
  · exact block_3 hr hr'

end HarmonicMap
