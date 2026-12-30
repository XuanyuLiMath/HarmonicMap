module

public import HarmonicMap.SixSphere.SelfWRFivePair
public import HarmonicMap.SixSphere.SelfWRFiveCost
public import HarmonicMap.SixSphere.SelfWRSixPairings
public import HarmonicMap.SixSphere.SelfWRSixWeighted
import HarmonicMap.SixSphere.SelfWRFiveCharge
import HarmonicMap.SixSphere.SelfWRFiveRearrange
import Mathlib.Tactic.Ring

/-!
# The even weak inequality for a positive moment budget

III.4B.1–3, `main.tex` lines 14104–14308. The same weighted mean
is used to complete the square and to estimate the two projections.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μₛ" => sphereMeasure 𝔼

/-- (WR5) for a remainder orthogonal to both low modes. -/
theorem self_wr_five_positive (a : 𝔼) (ha : ‖a‖ = 1) (b μ h₀ : ℝ) (hh₀ : 0 ≤ h₀)
    (hh₀' : h₀ ≤ 0.021) {η h : ℝ → ℝ}
    (hη : ContinuousOn η (Icc (-1) 1)) (hh : ContinuousOn h (Icc (-1) 1)) :
    let ν := (μₛ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let v := μ + 0.2 * b
    let Y := 10 * v
    let d : ℝ := 1.69
    let hy := 0.69 * b - 3.5 * v
    let K := 0.45 * b + 1.5 * v
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let A := fun t : ℝ => selfWRSixA b Y (t ^ 2)
    let D := fun t : ℝ => selfWRSixD b Y (t ^ 2)
    let W := fun t : ℝ => selfWRSixW (t ^ 2)
    let R := selfWRSixR b Y
    let F := fun t : ℝ => selfWRSixF b Y (t ^ 2)
    let f := fun t => F t + η t
    0 < R → R ≤ 1 → (∫ t, η t ∂ν) = 0 → (∫ t, (t ^ 2 - 1 / 7) * η t ∂ν) = 0 →
    (∫ t, r t * h t ∂ν) = 0 →
    0.405 * b ^ 2 + 39.8 * v ^ 2 + (18.57 - 2.17 * R) * (∫ t, η t ^ 2 ∂ν) -
      14 * R * (∫ t, (1 - t ^ 2) / W t * h t ^ 2 ∂ν) ≤
    -83.68 * μ ^ 2 + 84.9 / 14 * μ * b + 0.7015 * b ^ 2 + 28.9 * (∫ t, η t ^ 2 ∂ν) -
      75 * d * μ * hy + 37 * d / 14 * b * K - 6.25 * hy ^ 2 - 27 / 49 * K ^ 2 +
      2 * (∫ t, r t * A t * (1 - (h₀ + h t)) * f t ∂ν) - (∫ t, D t * f t ^ 2 ∂ν) := by
  intro ν v Y d hy K r A D W R F f hr hr' hm hx hz
  let C := ∫ t, W t * A t * F t ∂ν
  let c := C / (25 / 28)
  let E := ∫ t, η t ^ 2 ∂ν
  let B := ∫ t, selfWRSixK b Y c (t ^ 2) * η t ∂ν
  let M := ∫ t, r t * A t * η t ∂ν
  let S := -83.68 * μ ^ 2 + 84.9 / 14 * μ * b + 0.7015 * b ^ 2 - 75 * d * μ * hy +
    37 * d / 14 * b * K - 6.25 * hy ^ 2 - 27 / 49 * K ^ 2
  let P := ∫ t, (1 - t ^ 2) / W t * h t ^ 2 ∂ν
  let L := ∫ t, D t * f t ^ 2 + 2 * r t * h t * (A t * f t - c) ∂ν
  let I := ∫ t, r t * A t * F t ∂ν
  let T := ∫ t, r t * A t * (1 - (h₀ + h t)) * f t ∂ν
  let G := ∫ t, D t * f t ^ 2 ∂ν
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hL : L ≤ 1.229 * b ^ 2 - 0.578 * b * Y + 0.504 * Y ^ 2 + 2 * B +
      (5.33 + 2.17 * R) * E + 14 * R * P :=
    (self_wr_five_cost a ha b Y c hη hh hr hr').trans
      (add_le_add (add_le_add (add_le_add (self_wr_six_weighted a ha b Y hr hr')
        le_rfl) le_rfl) le_rfl)
  obtain ⟨hM, hB⟩ := self_wr_six_pairings a ha b Y hη hr hr' hm hx
  have hI := self_wr_five_pair a ha b μ h₀ hh₀ hh₀'
  have ht := self_wr_five_rearrange a ha b Y c h₀ hη hh hz
  refine (self_wr_five_charge b v h₀ R E M B S P L I T G hI hh₀ hh₀' hE hM hB hL ht).trans_eq ?_
  unfold S E T G
  ring

end HarmonicMap
