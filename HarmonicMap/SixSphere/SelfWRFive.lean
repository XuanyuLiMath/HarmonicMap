module

public import HarmonicMap.SixSphere.SelfWRFivePositive
public import HarmonicMap.SixSphere.SelfWRFiveResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weak rotation on the even average

III.4B.1–3, `main.tex` lines 14104–14308. The two moments are
computed from the input itself. The zero-budget case needs no
division by the budget.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μₛ" => sphereMeasure 𝔼

/-- (WR5), including the case in which both low moments vanish. -/
theorem self_wr_five (a : 𝔼) (ha : ‖a‖ = 1) {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hh : ContinuousOn h (Icc (-1) 1))
    {h₀ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 0.021) :
    let ν := (μₛ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let μ := ∫ t, f t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν)
    let v := μ + 0.2 * b
    let Y := 10 * v
    let d : ℝ := 1.69
    let hy := 0.69 * b - 3.5 * v
    let K := 0.45 * b + 1.5 * v
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let A := fun t : ℝ => selfWRSixA b Y (t ^ 2)
    let D := fun t : ℝ => selfWRSixD b Y (t ^ 2)
    let W := fun t : ℝ => selfWRSixW (t ^ 2)
    let R := (0.15 * b ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let η := fun t => f t - (μ + 21 / 8 * (t ^ 2 - 1 / 7) * b)
    R ≤ 1 → (∫ t, r t * h t ∂ν) = 0 →
    0.405 * b ^ 2 + 39.8 * v ^ 2 + (18.57 - 2.17 * R) * (∫ t, η t ^ 2 ∂ν) -
      14 * R * (∫ t, (1 - t ^ 2) / W t * h t ^ 2 ∂ν) ≤
    -83.68 * μ ^ 2 + 84.9 / 14 * μ * b + 0.7015 * b ^ 2 + 28.9 * (∫ t, η t ^ 2 ∂ν) -
      75 * d * μ * hy + 37 * d / 14 * b * K - 6.25 * hy ^ 2 - 27 / 49 * K ^ 2 +
      2 * (∫ t, r t * A t * (1 - (h₀ + h t)) * f t ∂ν) - (∫ t, D t * f t ^ 2 ∂ν) := by
  intro ν μ b v Y d hy K r A D W R η hr hz
  have hR : selfWRSixR b Y = R := by unfold selfWRSixR Y v R; ring
  have he : 0 ≤ ∫ t, η t ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  by_cases hp : 0 < R
  · obtain ⟨hη, hm, hx⟩ := self_wr_five_residual a ha hf
    have ht := self_wr_five_positive a ha b μ h₀ hh₀ hh₀' (η := η) hη hh
      (hR.symm ▸ hp) (hR.symm ▸ hr) hm hx hz
    have hF (t : ℝ) : selfWRSixF b Y (t ^ 2) + η t = f t := by
      unfold selfWRSixF Y v η
      ring
    unfold Y v at hF hR
    simpa only [hF, hR] using ht
  have hn : 0.15 * b ^ 2 + 6.5 * μ ^ 2 ≤ 0 := by
    by_contra! h
    exact hp (div_pos h (by norm_num))
  have hb : b = 0 := by nlinarith only [hn, sq_nonneg μ]
  have hm : μ = 0 := by nlinarith only [hn, sq_nonneg b]
  have hv : v = 0 := by simp [v, hb, hm]
  have hy' : hy = 0 := by simp [hy, hb, hv]
  have hk : K = 0 := by simp [K, hb, hv]
  have hR' : R = 0 := by simp [R, hb, hm]
  have hA (t : ℝ) : A t = 0 := by simp [A, selfWRSixA, Y, hv, hb]
  have hD (t : ℝ) : D t = 0 := by simp [D, selfWRSixD, Y, hv, hb]
  simp only [hb, hm, hv, hy', hk, hR', hA, hD, zero_pow (by decide : 2 ≠ 0), zero_mul,
    mul_zero, add_zero, zero_add, sub_zero, integral_zero]
  linarith only [he]

end HarmonicMap
