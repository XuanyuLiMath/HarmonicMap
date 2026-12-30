module

public import HarmonicMap.Defs.SelfOCBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Convert

/-!
# The odd radial blocks in the first direction

III.5D.2 of `main.tex`. The differences are positive sums in the
degree-thirteen Bernstein basis. Order four is the tangential complement.
-/

public section

namespace HarmonicMap

private theorem oc_odd_b_0 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCBlockB false 0 r ≤ 34300 := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockB, selfOCBlock, max_le_iff]
  refine ⟨?_, ?_⟩
  · apply sub_nonneg.mp
    convert (show (0 : ℝ) ≤
        (95538247490000 * (1 - r) ^ 13 +
          7725877912970000 * r * (1 - r) ^ 12 +
          202057273698043800 * r ^ 2 * (1 - r) ^ 11 +
          1714002041604237800 * r ^ 3 * (1 - r) ^ 10 +
          7587374410646541389 * r ^ 4 * (1 - r) ^ 9 +
          20807225837772618501 * r ^ 5 * (1 - r) ^ 8 +
          38252097328819944672 * r ^ 6 * (1 - r) ^ 7 +
          48936110652517376952 * r ^ 7 * (1 - r) ^ 6 +
          44080152155223669288 * r ^ 8 * (1 - r) ^ 5 +
          27668346826331627624 * r ^ 9 * (1 - r) ^ 4 +
          11649071303892162368 * r ^ 10 * (1 - r) ^ 3 +
          3014796171273678048 * r ^ 11 * (1 - r) ^ 2 +
          387283477647582032 * r ^ 12 * (1 - r) +
          9924080762924624 * r ^ 13) /
          1280000000000 by positivity) using 1
    ring
  · apply sub_nonneg.mp
    convert (show (0 : ℝ) ≤
        (384027134710000 * (1 - r) ^ 13 +
          4992352751230000 * r * (1 - r) ^ 12 +
          29362978663240200 * r ^ 2 * (1 - r) ^ 11 +
          103329244241522200 * r ^ 3 * (1 - r) ^ 10 +
          243690082467643231 * r ^ 4 * (1 - r) ^ 9 +
          411314541287843079 * r ^ 5 * (1 - r) ^ 8 +
          523427266740797088 * r ^ 6 * (1 - r) ^ 7 +
          529762111131155208 * r ^ 7 * (1 - r) ^ 6 +
          446596890912085752 * r ^ 8 * (1 - r) ^ 5 +
          313446081903434296 * r ^ 9 * (1 - r) ^ 4 +
          169858316973403072 * r ^ 10 * (1 - r) ^ 3 +
          62050786521333792 * r ^ 11 * (1 - r) ^ 2 +
          12429437872060528 * r ^ 12 * (1 - r) +
          853882927421296 * r ^ 13) /
          25600000000 by positivity) using 1
    ring

private theorem oc_odd_b_1 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCBlockB false 1 r ≤ 34300 := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockB, selfOCBlock, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply sub_nonneg.mp
    convert (show (0 : ℝ) ≤
        (4457993242930000 * (1 - r) ^ 13 +
          62417954092090000 * r * (1 - r) ^ 12 +
          477318449484016600 * r ^ 2 * (1 - r) ^ 11 +
          2403279927858162600 * r ^ 3 * (1 - r) ^ 10 +
          8242662636721092773 * r ^ 4 * (1 - r) ^ 9 +
          19630255053028716957 * r ^ 5 * (1 - r) ^ 8 +
          33006464628214139104 * r ^ 6 * (1 - r) ^ 7 +
          39590245493600355064 * r ^ 7 * (1 - r) ^ 6 +
          33903369742828880616 * r ^ 8 * (1 - r) ^ 5 +
          20463947571111120168 * r ^ 9 * (1 - r) ^ 4 +
          8404423271696890176 * r ^ 10 * (1 - r) ^ 3 +
          2167126513233811936 * r ^ 11 * (1 - r) ^ 2 +
          287579871816508624 * r ^ 12 * (1 - r) +
          9004081080201168 * r ^ 13) /
          960000000000 by positivity) using 1
    ring
  · apply sub_nonneg.mp
    convert (show (0 : ℝ) ≤
        (7231090017910000 * (1 - r) ^ 13 +
          101069083778410000 * r * (1 - r) ^ 12 +
          682296372873974200 * r ^ 2 * (1 - r) ^ 11 +
          2883337621627686000 * r ^ 3 * (1 - r) ^ 10 +
          8323602396503839951 * r ^ 4 * (1 - r) ^ 9 +
          17024738428211459559 * r ^ 5 * (1 - r) ^ 8 +
          25066728277363097648 * r ^ 6 * (1 - r) ^ 7 +
          26697339582008533568 * r ^ 7 * (1 - r) ^ 6 +
          20495197255233527992 * r ^ 8 * (1 - r) ^ 5 +
          11191529533141194616 * r ^ 9 * (1 - r) ^ 4 +
          4216955039511438912 * r ^ 10 * (1 - r) ^ 3 +
          1021443877581477632 * r ^ 11 * (1 - r) ^ 2 +
          131520826907093488 * r ^ 12 * (1 - r) +
          4073132062120816 * r ^ 13) /
          576000000000 by positivity) using 1
    ring
  · apply sub_nonneg.mp
    convert (show (0 : ℝ) ≤
        (2908241404130000 * (1 - r) ^ 13 +
          37807138253690000 * r * (1 - r) ^ 12 +
          225069415989720600 * r ^ 2 * (1 - r) ^ 11 +
          812249492724566600 * r ^ 3 * (1 - r) ^ 10 +
          1986724647402929693 * r ^ 4 * (1 - r) ^ 9 +
          3494121543863529237 * r ^ 5 * (1 - r) ^ 8 +
          4583852360222391264 * r ^ 6 * (1 - r) ^ 7 +
          4602856893393465624 * r ^ 7 * (1 - r) ^ 6 +
          3599968592736257256 * r ^ 8 * (1 - r) ^ 5 +
          2195992645710302888 * r ^ 9 * (1 - r) ^ 4 +
          1011836710920209216 * r ^ 10 * (1 - r) ^ 3 +
          323132839564001376 * r ^ 11 * (1 - r) ^ 2 +
          60118393616181584 * r ^ 12 * (1 - r) +
          4317808782263888 * r ^ 13) /
          128000000000 by positivity) using 1
    ring

private theorem oc_odd_b_2 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCBlockB false 2 r ≤ 34300 := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockB, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (123758773090000 * (1 - r) ^ 13 +
        2065548355390000 * r * (1 - r) ^ 12 +
        20398422094945800 * r ^ 2 * (1 - r) ^ 11 +
        122399815172422000 * r ^ 3 * (1 - r) ^ 10 +
        463809268267375949 * r ^ 4 * (1 - r) ^ 9 +
        1169100056603843541 * r ^ 5 * (1 - r) ^ 8 +
        2036999575823765552 * r ^ 6 * (1 - r) ^ 7 +
        2508074129347401632 * r ^ 7 * (1 - r) ^ 6 +
        2196892789595604808 * r ^ 8 * (1 - r) ^ 5 +
        1354860174564147784 * r ^ 9 * (1 - r) ^ 4 +
        567902217398973888 * r ^ 10 * (1 - r) ^ 3 +
        148933250882359168 * r ^ 11 * (1 - r) ^ 2 +
        19894605571621712 * r ^ 12 * (1 - r) +
        587662599813584 * r ^ 13) /
        64000000000 by positivity) using 1
  ring

private theorem oc_odd_b_3 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCBlockB false 3 r ≤ 34300 := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockB, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (362075561190000 * (1 - r) ^ 13 +
        4703034729210000 * r * (1 - r) ^ 12 +
        28664266201497800 * r ^ 2 * (1 - r) ^ 11 +
        108580466842295200 * r ^ 3 * (1 - r) ^ 10 +
        284687264913154359 * r ^ 4 * (1 - r) ^ 9 +
        543560535456693231 * r ^ 5 * (1 - r) ^ 8 +
        773782042077171232 * r ^ 6 * (1 - r) ^ 7 +
        827227954683300112 * r ^ 7 * (1 - r) ^ 6 +
        660801779863679528 * r ^ 8 * (1 - r) ^ 5 +
        387510587623073544 * r ^ 9 * (1 - r) ^ 4 +
        161038355491772608 * r ^ 10 * (1 - r) ^ 3 +
        44374681654967488 * r ^ 11 * (1 - r) ^ 2 +
        7087255400118192 * r ^ 12 * (1 - r) +
        465778519044144 * r ^ 13) /
        16000000000 by positivity) using 1
  ring

private theorem oc_odd_b_4 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    selfOCBlockB false 4 r ≤ 34300 := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockB, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (986434850710000 * (1 - r) ^ 13 +
        13256651966890000 * r * (1 - r) ^ 12 +
        83723626184710200 * r ^ 2 * (1 - r) ^ 11 +
        327810901520186800 * r ^ 3 * (1 - r) ^ 10 +
        885998007908179231 * r ^ 4 * (1 - r) ^ 9 +
        1744045404348449079 * r ^ 5 * (1 - r) ^ 8 +
        2570101542581111088 * r ^ 6 * (1 - r) ^ 7 +
        2864908131059131008 * r ^ 7 * (1 - r) ^ 6 +
        2404989252659245752 * r ^ 8 * (1 - r) ^ 5 +
        1489214440890251896 * r ^ 9 * (1 - r) ^ 4 +
        651539672821713472 * r ^ 10 * (1 - r) ^ 3 +
        185704051261627392 * r ^ 11 * (1 - r) ^ 2 +
        29225031555263728 * r ^ 12 * (1 - r) +
        1623987514397296 * r ^ 13) /
        64000000000 by positivity) using 1
  ring

/-- The odd bound for the first direction, uniformly in the transverse order. -/
theorem self_oc_odd_b {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℕ) (hp : p ≤ 4) :
    selfOCBlockB false p r ≤ 34300 := by
  interval_cases p
  · exact oc_odd_b_0 hr hr'
  · exact oc_odd_b_1 hr hr'
  · exact oc_odd_b_2 hr hr'
  · exact oc_odd_b_3 hr hr'
  · exact oc_odd_b_4 hr hr'

end HarmonicMap
