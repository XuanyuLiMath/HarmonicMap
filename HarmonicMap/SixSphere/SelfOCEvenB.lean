module

public import HarmonicMap.Defs.SelfOCBlock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Convert

/-!
# The even radial blocks in the first direction

III.5G.2 of `main.tex`. The differences are positive sums in the
degree-thirteen Bernstein basis. Order four is the tangential complement.
-/

public section

namespace HarmonicMap

private theorem oc_even_b_0 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * selfOCBlockB true 0 r ≤ 20000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockB, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (19200000000000000 * (1 - r) ^ 13 +
        204740901533630000 * r * (1 - r) ^ 12 +
        959180465888760000 * r ^ 2 * (1 - r) ^ 11 +
        2585367542995730600 * r ^ 3 * (1 - r) ^ 10 +
        4409398165927318000 * r ^ 4 * (1 - r) ^ 9 +
        5005102591332221443 * r ^ 5 * (1 - r) ^ 8 +
        4227464392708735544 * r ^ 6 * (1 - r) ^ 7 +
        3790403643423263720 * r ^ 7 * (1 - r) ^ 6 +
        4482662639579335904 * r ^ 8 * (1 - r) ^ 5 +
        4698974171239343352 * r ^ 9 * (1 - r) ^ 4 +
        3243515337572517536 * r ^ 10 * (1 - r) ^ 3 +
        1277664606945371680 * r ^ 11 * (1 - r) ^ 2 +
        223756160708733696 * r ^ 12 * (1 - r) +
        2923631599379888 * r ^ 13) /
        960000000000 by positivity) using 1
  ring

private theorem oc_even_b_1 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * selfOCBlockB true 1 r ≤ 20000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockB, selfOCBlock, mul_max_of_nonneg _ _ hr, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply sub_nonneg.mp
    convert (show (0 : ℝ) ≤
        (43200000000000000 * (1 - r) ^ 13 +
          498570959359510000 * r * (1 - r) ^ 12 +
          2624056635086520000 * r ^ 2 * (1 - r) ^ 11 +
          8393104347529256200 * r ^ 3 * (1 - r) ^ 10 +
          18406164973054406000 * r ^ 4 * (1 - r) ^ 9 +
          29740094498436992111 * r ^ 5 * (1 - r) ^ 8 +
          37255591531314844888 * r ^ 6 * (1 - r) ^ 7 +
          37387595553760226440 * r ^ 7 * (1 - r) ^ 6 +
          30245868668662352608 * r ^ 8 * (1 - r) ^ 5 +
          19173823172861062104 * r ^ 9 * (1 - r) ^ 4 +
          8903834036854922272 * r ^ 10 * (1 - r) ^ 3 +
          2677476141871859360 * r ^ 11 * (1 - r) ^ 2 +
          398775356330126592 * r ^ 12 * (1 - r) +
          6826440404427376 * r ^ 13) /
          2160000000000 by positivity) using 1
    ring
  · apply sub_nonneg.mp
    convert (show (0 : ℝ) ≤
        (2304000000000000 * (1 - r) ^ 13 +
          26879902201030000 * r * (1 - r) ^ 12 +
          143430012344436000 * r ^ 2 * (1 - r) ^ 11 +
          465616697045200600 * r ^ 3 * (1 - r) ^ 10 +
          1032107434433337560 * r ^ 4 * (1 - r) ^ 9 +
          1663172795763414143 * r ^ 5 * (1 - r) ^ 8 +
          2027102321998558384 * r ^ 6 * (1 - r) ^ 7 +
          1919684940767080960 * r ^ 7 * (1 - r) ^ 6 +
          1435466214766599424 * r ^ 8 * (1 - r) ^ 5 +
          845943022611090552 * r ^ 9 * (1 - r) ^ 4 +
          377565605904600256 * r ^ 10 * (1 - r) ^ 3 +
          114148754554728320 * r ^ 11 * (1 - r) ^ 2 +
          17894215902443136 * r ^ 12 * (1 - r) +
          423687907864048 * r ^ 13) /
          115200000000 by positivity) using 1
    ring
  · apply sub_nonneg.mp
    convert (show (0 : ℝ) ≤
        (640000000000000 * (1 - r) ^ 13 +
          7068546782710000 * r * (1 - r) ^ 12 +
          34902561392520000 * r ^ 2 * (1 - r) ^ 11 +
          100917424841600200 * r ^ 3 * (1 - r) ^ 10 +
          187013664023602000 * r ^ 4 * (1 - r) ^ 9 +
          227768021506281231 * r ^ 5 * (1 - r) ^ 8 +
          181947040567321848 * r ^ 6 * (1 - r) ^ 7 +
          104260296773475240 * r ^ 7 * (1 - r) ^ 6 +
          76778214750319968 * r ^ 8 * (1 - r) ^ 5 +
          90640441536645784 * r ^ 9 * (1 - r) ^ 4 +
          80909204048228512 * r ^ 10 * (1 - r) ^ 3 +
          40394015435254560 * r ^ 11 * (1 - r) ^ 2 +
          9433438119039232 * r ^ 12 * (1 - r) +
          575373642941296 * r ^ 13) /
          32000000000 by positivity) using 1
    ring

private theorem oc_even_b_2 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * selfOCBlockB true 2 r ≤ 20000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockB, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (28800000000000000 * (1 - r) ^ 13 +
        328163328025170000 * r * (1 - r) ^ 12 +
        1697171651447340000 * r ^ 2 * (1 - r) ^ 11 +
        5313354514328275400 * r ^ 3 * (1 - r) ^ 10 +
        11383335910363697000 * r ^ 4 * (1 - r) ^ 9 +
        18015778793318950237 * r ^ 5 * (1 - r) ^ 8 +
        22345494913601742896 * r ^ 6 * (1 - r) ^ 7 +
        22640282231757128480 * r ^ 7 * (1 - r) ^ 6 +
        18881560296388171136 * r ^ 8 * (1 - r) ^ 5 +
        12479765507800504168 * r ^ 9 * (1 - r) ^ 4 +
        6028528494539429824 * r ^ 10 * (1 - r) ^ 3 +
        1863225994895845120 * r ^ 11 * (1 - r) ^ 2 +
        279780117707515264 * r ^ 12 * (1 - r) +
        4100949604694992 * r ^ 13) /
        1440000000000 by positivity) using 1
  ring

private theorem oc_even_b_3 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * selfOCBlockB true 3 r ≤ 20000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockB, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (320000000000000 * (1 - r) ^ 13 +
        3887393961190000 * r * (1 - r) ^ 12 +
        21722640736020000 * r ^ 2 * (1 - r) ^ 11 +
        74244540281477800 * r ^ 3 * (1 - r) ^ 10 +
        174174864976817400 * r ^ 4 * (1 - r) ^ 9 +
        298407634976336959 * r ^ 5 * (1 - r) ^ 8 +
        387462712192356272 * r ^ 6 * (1 - r) ^ 7 +
        389120563036814960 * r ^ 7 * (1 - r) ^ 6 +
        303547390366485152 * r ^ 8 * (1 - r) ^ 5 +
        181168239353194376 * r ^ 9 * (1 - r) ^ 4 +
        79370066029879168 * r ^ 10 * (1 - r) ^ 3 +
        23497784373893440 * r ^ 11 * (1 - r) ^ 2 +
        3978146385074048 * r ^ 12 * (1 - r) +
        249664439044144 * r ^ 13) /
        16000000000 by positivity) using 1
  ring

private theorem oc_even_b_4 {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r * selfOCBlockB true 4 r ≤ 20000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  have hr₀ := sub_nonneg.mpr hr'
  norm_num [selfOCBlockB, selfOCBlock]
  apply sub_nonneg.mp
  convert (show (0 : ℝ) ≤
      (1280000000000000 * (1 - r) ^ 13 +
        14893634850710000 * r * (1 - r) ^ 12 +
        79316617116180000 * r ^ 2 * (1 - r) ^ 11 +
        257706209068530200 * r ^ 3 * (1 - r) ^ 10 +
        575717492451656600 * r ^ 4 * (1 - r) ^ 9 +
        948456515456522631 * r ^ 5 * (1 - r) ^ 8 +
        1211019288891926448 * r ^ 6 * (1 - r) ^ 7 +
        1239965453689184640 * r ^ 7 * (1 - r) ^ 6 +
        1027669077369946368 * r ^ 8 * (1 - r) ^ 5 +
        671137775289299384 * r ^ 9 * (1 - r) ^ 4 +
        322812665600952512 * r ^ 10 * (1 - r) ^ 3 +
        101770207220760960 * r ^ 11 * (1 - r) ^ 2 +
        16823444040866432 * r ^ 12 * (1 - r) +
        708787514397296 * r ^ 13) /
        64000000000 by positivity) using 1
  ring

/-- The even bound for the first direction, uniformly in the transverse order. -/
theorem self_oc_even_b {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℕ) (hp : p ≤ 4) :
    r * selfOCBlockB true p r ≤ 20000 * (1 - 0.42 * r * (1 - r ^ 2)) := by
  interval_cases p
  · exact oc_even_b_0 hr hr'
  · exact oc_even_b_1 hr hr'
  · exact oc_even_b_2 hr hr'
  · exact oc_even_b_3 hr hr'
  · exact oc_even_b_4 hr hr'

end HarmonicMap
