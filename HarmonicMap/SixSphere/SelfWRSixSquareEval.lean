module

public import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.Ring

/-!
# Row expansion of the squared endpoint polynomial

III.4B.2–3, `main.tex` lines 14255–14308. Collect the symmetric products
by their first index before inserting the coefficients.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integral of a squared polynomial through degree six in the squared height. -/
theorem self_wr_six_square_eval (a : 𝔼) (ha : ‖a‖ = 1)
    (a0 a1 a2 a3 a4 a5 a6 : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (a0 * (t ^ 2) ^ 0 + a1 * (t ^ 2) ^ 1 + a2 * (t ^ 2) ^ 2 +
        a3 * (t ^ 2) ^ 3 + a4 * (t ^ 2) ^ 4 + a5 * (t ^ 2) ^ 5 +
        a6 * (t ^ 2) ^ 6) ^ 2 ∂ν) =
      a0 * (a0 * (15 / 15) + 2 * a1 * (15 / 105) + 2 * a2 * (15 / 315) +
        2 * a3 * (15 / 693) + 2 * a4 * (15 / 1287) + 2 * a5 * (15 / 2145) +
        2 * a6 * (15 / 3315)) +
      a1 * (a1 * (15 / 315) + 2 * a2 * (15 / 693) + 2 * a3 * (15 / 1287) +
        2 * a4 * (15 / 2145) + 2 * a5 * (15 / 3315) + 2 * a6 * (15 / 4845)) +
      a2 * (a2 * (15 / 1287) + 2 * a3 * (15 / 2145) + 2 * a4 * (15 / 3315) +
        2 * a5 * (15 / 4845) + 2 * a6 * (15 / 6783)) +
      a3 * (a3 * (15 / 3315) + 2 * a4 * (15 / 4845) + 2 * a5 * (15 / 6783) +
        2 * a6 * (15 / 9177)) +
      a4 * (a4 * (15 / 6783) + 2 * a5 * (15 / 9177) + 2 * a6 * (15 / 12075)) +
      a5 * (a5 * (15 / 12075) + 2 * a6 * (15 / 15525)) +
      a6 * (a6 * (15 / 19575)) := by
  intro ν
  let c0 := a0 ^ 2
  let c1 := 2 * a0 * a1
  let c2 := 2 * a0 * a2 + a1 ^ 2
  let c3 := 2 * a0 * a3 + 2 * a1 * a2
  let c4 := 2 * a0 * a4 + 2 * a1 * a3 + a2 ^ 2
  let c5 := 2 * a0 * a5 + 2 * a1 * a4 + 2 * a2 * a3
  let c6 := 2 * a0 * a6 + 2 * a1 * a5 + 2 * a2 * a4 + a3 ^ 2
  let c7 := 2 * a1 * a6 + 2 * a2 * a5 + 2 * a3 * a4
  let c8 := 2 * a2 * a6 + 2 * a3 * a5 + a4 ^ 2
  let c9 := 2 * a3 * a6 + 2 * a4 * a5
  let c10 := 2 * a4 * a6 + a5 ^ 2
  let c11 := 2 * a5 * a6
  let c12 := a6 ^ 2
  calc
    _ = ∫ t, c0 * (t ^ 2) ^ 0 + c1 * (t ^ 2) ^ 1 + c2 * (t ^ 2) ^ 2 +
        c3 * (t ^ 2) ^ 3 + c4 * (t ^ 2) ^ 4 + c5 * (t ^ 2) ^ 5 +
        c6 * (t ^ 2) ^ 6 + c7 * (t ^ 2) ^ 7 + c8 * (t ^ 2) ^ 8 +
        c9 * (t ^ 2) ^ 9 + c10 * (t ^ 2) ^ 10 + c11 * (t ^ 2) ^ 11 +
        c12 * (t ^ 2) ^ 12 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      unfold c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      ring
    _ = _ := by
      rw [self_wr_six_eval_12 a ha c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12]
      unfold c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      ring

end HarmonicMap
