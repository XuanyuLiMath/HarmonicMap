module

public import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.Ring

/-!
# The low moments in (WR6)

III.4B.2–3, `main.tex` lines 14255–14308. Use the shifted coordinate
Y = 1.8 b + z throughout both moment calculations.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weighted mean before normalization. -/
theorem self_wr_six_average (a : 𝔼) (ha : ‖a‖ = 1) (b z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 1.8 * b + z
    let f := fun x => selfWRSixW x * selfWRSixA b Y x * selfWRSixF b Y x
    (∫ t, f (t ^ 2) ∂ν) =
      18231777 / 112112000 * b ^ 2 + 3364203 / 2038400 * b * z - 116723 / 137984 * z ^ 2 := by
  intro ν Y f
  let c0 := -4130199 / 1400000 * b ^ 2 + 1289923 / 280000 * b * z - 13681 / 14000 * z ^ 2
  let c1 := 83855427 / 5600000 * b ^ 2 - 31755079 / 1120000 * b * z + 54913 / 56000 * z ^ 2
  let c2 := 80358219 / 2240000 * b ^ 2 + 11279007 / 448000 * b * z - 4119 / 22400 * z ^ 2
  let c3 := -10831293 / 320000 * b ^ 2 - 618003 / 128000 * b * z - 9 / 6400 * z ^ 2
  let c4 := -567 / 3200 * b ^ 2 - 189 / 5120 * b * z
  calc
    _ = ∫ t, c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [f, selfWRSixW, selfWRSixA, selfWRSixF, Y, c0, c1, c2, c3, c4]
      ring
    _ = _ := by
      rw [self_wr_six_eval_4 a ha c0 c1 c2 c3 c4]
      unfold c0 c1 c2 c3 c4
      ring

/-- The enlarged low cost before subtracting the mean correction. -/
theorem self_wr_six_four (a : 𝔼) (ha : ‖a‖ = 1) (b z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 1.8 * b + z
    let f := fun x => (selfWRSixD b Y x + selfWRSixW x * selfWRSixA b Y x ^ 2 / 14) *
      selfWRSixF b Y x ^ 2
    (∫ t, f (t ^ 2) ∂ν) =
      3745627097905901739 / 1419517299200000000 * b ^ 4 -
      688123010620929547 / 283903459840000000 * b ^ 3 * z +
      884682595293423709 / 681368303616000000 * b ^ 2 * z ^ 2 -
      135251289248087 / 448268620800000 * b * z ^ 3 + 405989932561 / 4218998784000 * z ^ 4 := by
  intro ν Y f
  let c0 := 17304283154601 / 27440000000000 * b ^ 4 - 4914132934677 / 2744000000000 * b ^ 3 * z +
      2768615666081 / 1097600000000 * b ^ 2 * z ^ 2 - 26720136563 / 27440000000 * b * z ^ 3 +
      305469761 / 2744000000 * z ^ 4
  let c1 := -510040415269143 /
        109760000000000 * b ^ 4 + 171792799844811 / 10976000000000 * b ^ 3 * z -
      120794665323383 / 4390400000000 * b ^ 2 * z ^ 2 + 713009331809 / 109760000000 * b * z ^ 3 -
      1273828223 / 10976000000 * z ^ 4
  let c2 := -551103273729 / 28000000000 * b ^ 4 + 1677505843401 / 313600000000 * b ^ 3 * z +
      5365747185991 / 62720000000 * b ^ 2 * z ^ 2 - 19142783441 / 3136000000 * b * z ^ 3 +
      2554553 / 78400000 * z ^ 4
  let c3 := 11805794348581701 /
        87808000000000 * b ^ 4 - 992814939167301 / 4390400000000 * b ^ 3 * z -
      258718650540969 / 3512320000000 * b ^ 2 * z ^ 2 + 148406210187 / 87808000000 * b * z ^ 3 -
      26550189 / 8780800000 * z ^ 4
  let c4 := 31629375115011 / 250880000000 * b ^ 4 + 17105063109003 / 100352000000 * b ^ 3 * z +
      208232020467 / 10035200000 * b ^ 2 * z ^ 2 - 2278503 / 14336000 * b * z ^ 3 -
      621 / 12544000 * z ^ 4
  let c5 := -39219503921883 / 358400000000 * b ^ 4 - 1095374051559 / 35840000000 * b ^ 3 * z -
      120646384767 / 57344000000 * b ^ 2 * z ^ 2 - 3726459 / 1433600000 * b * z ^ 3 -
      27 / 143360000 * z ^ 4
  let c6 := -293465511 / 256000000 * b ^ 4 - 164906361 / 409600000 * b ^ 3 * z -
      5598153 / 163840000 * b ^ 2 * z ^ 2 - 81 / 8192000 * b * z ^ 3
  let c7 := -15309 / 5120000 * b ^ 4 - 5103 / 4096000 * b ^ 3 * z - 1701 / 13107200 * b ^ 2 * z ^ 2
  calc
    _ = ∫ t, c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + c7 * (t ^ 2) ^ 7 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [f, selfWRSixW, selfWRSixA, selfWRSixD, selfWRSixF,
        Y, c0, c1, c2, c3, c4, c5, c6, c7]
      ring
    _ = _ := by
      rw [self_wr_six_eval_7 a ha c0 c1 c2 c3 c4 c5 c6 c7]
      unfold c0 c1 c2 c3 c4 c5 c6 c7
      ring

end HarmonicMap
