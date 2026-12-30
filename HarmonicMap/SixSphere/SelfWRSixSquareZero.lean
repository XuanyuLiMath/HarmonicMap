module

public import HarmonicMap.SixSphere.SelfWRSixEval
public import HarmonicMap.SixSphere.SelfWRSixSquareEval
import Mathlib.Tactic.Ring

/-!
# The squared norm at the lower endpoint

III.4B.2–3, `main.tex` lines 14255–14308. Insert the seven coefficients
of the cubic profile in the signed moment formula.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The square integral for the endpoint zero. -/
theorem self_wr_six_square_zero (a : 𝔼) (ha : ‖a‖ = 1) (b z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 1.8 * b + z
    let C := 18231777 / 112112000 * b ^ 2 + 3364203 / 2038400 * b * z - 116723 / 137984 * z ^ 2
    let f := fun x => selfWRSixB b Y C 0 x
    (∫ t, f (t ^ 2) ^ 2 ∂ν) =
      99646606098745137056841783588035019207 / 5312790680184799651840000000000000000 * b ^ 6 -
      65333829568112229842932437589500261 / 1644826835970526208000000000000000 * b ^ 5 * z +
      34034329161173385488408166314602947 / 972593259530398105600000000000000 * b ^ 4 * z ^ 2 -
      1313912836997007320348580828461663041 / 85004650882956794429440000000000000 * b ^ 3 * z ^ 3 +
      36801065868495803406961201131186897 / 12364312855702806462464000000000000 * b ^ 2 * z ^ 4 -
      20946461719013005485179304749 / 338214791311499182080000000000 * b * z ^ 5 +
      2229732623566247344926137 / 6504130602144215040000000000 * z ^ 6 := by
  intro ν Y C f
  let a0 := -32784474617091 / 19619600000000 * b ^ 3 + 7176681830727 / 1961960000000 * b ^ 2 * z -
      76174491703 / 39239200000 * b * z ^ 2 + 251032669 / 12073600000 * z ^ 3
  let a1 := 46917324999819 / 11211200000000 * b ^ 3 - 24747503989683 / 1121120000000 * b ^ 2 * z +
      174159332537 / 8968960000 * b * z ^ 2 - 1336691331 / 6899200000 * z ^ 3
  let a2 := 37099460078559 / 980980000000 * b ^ 3 - 13277176461663 / 313913600000 * b ^ 2 * z -
      27755603973269 / 1255654400000 * b * z ^ 2 + 3401527607 / 19317760000 * z ^ 3
  let a3 := 1659793629921831 /
        62782720000000 * b ^ 3 + 73332170127927 / 1255654400000 * b ^ 2 * z +
      18989079452067 / 2511308800000 * b * z ^ 2 - 1204976061 / 38635520000 * z ^ 3
  let a4 := -104750270901 / 2508800000 * b ^ 3 - 5845226409 / 501760000 * b ^ 2 * z -
      80040879 / 100352000 * b * z ^ 2 - 621 / 1254400 * z ^ 3
  let a5 := -13980033 / 32000000 * b ^ 3 - 54978831 / 358400000 * b ^ 2 * z -
      3729051 / 286720000 * b * z ^ 2 - 27 / 14336000 * z ^ 3
  let a6 := -729 / 640000 * b ^ 3 - 243 / 512000 * b ^ 2 * z - 81 / 1638400 * b * z ^ 2
  calc
    _ = ∫ t, (a0 * (t ^ 2) ^ 0 + a1 * (t ^ 2) ^ 1 + a2 * (t ^ 2) ^ 2 +
        a3 * (t ^ 2) ^ 3 + a4 * (t ^ 2) ^ 4 + a5 * (t ^ 2) ^ 5 +
        a6 * (t ^ 2) ^ 6) ^ 2 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      apply congrArg (fun v : ℝ => v ^ 2)
      dsimp only [f, selfWRSixB, selfWRSixW, selfWRSixA, selfWRSixD, selfWRSixF,
        Y, C, a0, a1, a2, a3, a4, a5, a6]
      ring
    _ = _ := by
      rw [self_wr_six_square_eval a ha a0 a1 a2 a3 a4 a5 a6]
      unfold a0 a1 a2 a3 a4 a5 a6
      ring

end HarmonicMap
