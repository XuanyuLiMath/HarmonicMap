module

public import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.Ring

/-!
# The two low coefficients at the upper endpoint

III.4B.2–3, `main.tex` lines 14255–14308. Integrate the endpoint polynomial
against one and the centered squared height.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The mean integral for the endpoint one. -/
theorem self_wr_six_mean_one (a : 𝔼) (ha : ‖a‖ = 1) (b z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 1.8 * b + z
    let C := 18231777 / 112112000 * b ^ 2 + 3364203 / 2038400 * b * z - 116723 / 137984 * z ^ 2
    let f := fun x => selfWRSixB b Y C 1 x
    (∫ t, f (t ^ 2) ∂ν) =
      6613583979222543 / 4109129024000000 * b ^ 3 -
      1698275588944667 / 1643651609600000 * b ^ 2 * z -
      52004445170039 / 123273870720000 * b * z ^ 2 + 3533513293 / 9064255200 * z ^ 3 := by
  intro ν Y C f
  let c0 := -33229293992091 / 19619600000000 * b ^ 3 + 6416922830727 / 1961960000000 * b ^ 2 * z -
      139092346703 / 39239200000 * b * z ^ 2 + 5456232669 / 12073600000 * z ^ 3
  let c1 := 11233144467819 / 11211200000000 * b ^ 3 - 15206774791683 / 1121120000000 * b ^ 2 * z +
      274926078617 / 8968960000 * b * z ^ 2 - 3428627331 / 6899200000 * z ^ 3
  let c2 := 56571775741359 / 980980000000 * b ^ 3 - 23939671745103 / 313913600000 * b ^ 2 * z -
      37570250014469 / 1255654400000 * b * z ^ 2 + 3890508407 / 19317760000 * z ^ 3
  let c3 := 2620934290401831 /
        62782720000000 * b ^ 3 + 81341675631927 / 1255654400000 * b ^ 2 * z +
      20657726432067 / 2511308800000 * b * z ^ 2 - 1204976061 / 38635520000 * z ^ 3
  let c4 := -104750270901 / 2508800000 * b ^ 3 - 5845226409 / 501760000 * b ^ 2 * z -
      80040879 / 100352000 * b * z ^ 2 - 621 / 1254400 * z ^ 3
  let c5 := -13980033 / 32000000 * b ^ 3 - 54978831 / 358400000 * b ^ 2 * z -
      3729051 / 286720000 * b * z ^ 2 - 27 / 14336000 * z ^ 3
  let c6 := -729 / 640000 * b ^ 3 - 243 / 512000 * b ^ 2 * z - 81 / 1638400 * b * z ^ 2
  calc
    _ = ∫ t, c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + 0 * (t ^ 2) ^ 7 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [f, selfWRSixB, selfWRSixW, selfWRSixA, selfWRSixD, selfWRSixF,
        Y, C, c0, c1, c2, c3, c4, c5, c6]
      ring
    _ = _ := by
      rw [self_wr_six_eval_7 a ha c0 c1 c2 c3 c4 c5 c6 0]
      unfold c0 c1 c2 c3 c4 c5 c6
      ring

/-- The moment integral for the endpoint one. -/
theorem self_wr_six_moment_one (a : 𝔼) (ha : ‖a‖ = 1) (b z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 1.8 * b + z
    let C := 18231777 / 112112000 * b ^ 2 + 3364203 / 2038400 * b * z - 116723 / 137984 * z ^ 2
    let f := fun x => (x - 1 / 7) * selfWRSixB b Y C 1 x
    (∫ t, f (t ^ 2) ∂ν) =
      180576479384401798431 / 177617102062400000000 * b ^ 3 -
      35839385669644171049 / 35523420412480000000 * b ^ 2 * z +
      7777823757523217477 / 17051241797990400000 * b * z ^ 2 -
      3884298614831 / 359548789600000 * z ^ 3 := by
  intro ν Y C f
  let c0 := 33229293992091 / 137337200000000 * b ^ 3 - 6416922830727 / 13733720000000 * b ^ 2 * z +
      139092346703 / 274674400000 * b * z ^ 2 - 5456232669 / 84515200000 * z ^ 3
  let c1 := -144150320436183 /
        78478400000000 * b ^ 3 + 40874466114591 / 7847840000000 * b ^ 2 * z -
      355338452387 / 44844800000 * b * z ^ 2 + 25253558007 / 48294400000 * z ^ 3
  let c2 := -3975317980385589 /
        549348800000000 * b ^ 3 - 36660042791223 / 13733720000000 * b ^ 2 * z +
      306997807059129 / 8789580800000 * b * z ^ 2 - 355458020473 / 676121600000 * z ^ 3
  let c3 := 22723221241727001 /
        439479040000000 * b ^ 3 - 751652484494811 / 8789580800000 * b ^ 2 * z -
      42049325125741 / 1352243200000 * b * z ^ 2 + 55672093759 / 270448640000 * z ^ 3
  let c4 := 1497708254436453 /
        31391360000000 * b ^ 3 + 166862688146289 / 2511308800000 * b ^ 2 * z +
      106856492727 / 12812800000 * b * z ^ 2 - 1202243661 / 38635520000 * z ^ 3
  let c5 := -522968472657 / 12544000000 * b ^ 3 - 2083653801 / 179200000 * b ^ 2 * z -
      1597088529 / 2007040000 * b * z ^ 2 - 49653 / 100352000 * z ^ 3
  let c6 := -97823781 / 224000000 * b ^ 3 - 54954531 / 358400000 * b ^ 2 * z -
      1863513 / 143360000 * b * z ^ 2 - 27 / 14336000 * z ^ 3
  let c7 := -729 / 640000 * b ^ 3 - 243 / 512000 * b ^ 2 * z - 81 / 1638400 * b * z ^ 2
  calc
    _ = ∫ t, c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + c7 * (t ^ 2) ^ 7 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [f, selfWRSixB, selfWRSixW, selfWRSixA, selfWRSixD, selfWRSixF,
        Y, C, c0, c1, c2, c3, c4, c5, c6, c7]
      ring
    _ = _ := by
      rw [self_wr_six_eval_7 a ha c0 c1 c2 c3 c4 c5 c6 c7]
      unfold c0 c1 c2 c3 c4 c5 c6 c7
      ring

end HarmonicMap
