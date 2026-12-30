module

public import HarmonicMap.Defs.SelfWRFour
public import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial projections of the odd weak coupling

III.4B.6, `main.tex` (4B.3), lines 14445–14496. Integrating the
low term uses the first three moments of the squared height. For
the squared projection, remove the linear component before bounding
the resulting quartic in the two weak moments.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wr_four_projection (a : 𝔼) (ha : ‖a‖ = 1) (g : ℝ → ℝ) (u v w : ℝ)
    (hg : ∀ x, g x = u + v * x + w * x ^ 2) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, t ^ 2 * g (t ^ 2) ^ 2 ∂ν) - 7 * (∫ t, t ^ 2 * g (t ^ 2) ∂ν) ^ 2 =
      4 / 693 * (v + 10 / 13 * w) ^ 2 + 128 / 429429 * w ^ 2 := by
  intro ν
  have hm : (∫ t, t ^ 2 * g (t ^ 2) ∂ν) = u / 7 + v / 21 + 15 / 693 * w := by
    calc
      _ = ∫ t, 0 * (t ^ 2) ^ 0 + u * (t ^ 2) ^ 1 + v * (t ^ 2) ^ 2 +
          w * (t ^ 2) ^ 3 + 0 * (t ^ 2) ^ 4 ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [hg]
        ring
      _ = _ := by rw [self_wr_six_eval_4 a ha 0 u v w 0]; ring
  rw [hm, sub_eq_iff_eq_add]
  calc
    _ = ∫ t, 0 * (t ^ 2) ^ 0 + u ^ 2 * (t ^ 2) ^ 1 + 2 * u * v * (t ^ 2) ^ 2 +
        (v ^ 2 + 2 * u * w) * (t ^ 2) ^ 3 + 2 * v * w * (t ^ 2) ^ 4 +
        w ^ 2 * (t ^ 2) ^ 5 + 0 * (t ^ 2) ^ 6 + 0 * (t ^ 2) ^ 7 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [hg]
      ring
    _ = _ := by
      rw [self_wr_six_eval_7 a ha 0 (u ^ 2) (2 * u * v) (v ^ 2 + 2 * u * w)
        (2 * v * w) (w ^ 2) 0 0]
      ring

private theorem wr_four_low (a : 𝔼) (ha : ‖a‖ = 1) (b v : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 10 * v
    let f := fun x => 2 * selfWRFourC b Y x * selfWRSixF b Y x - selfWRSixD b Y x
    0.84 * b ^ 2 + 26.3 * b * v - 74 * v ^ 2 ≤ ∫ t, t ^ 2 * f (t ^ 2) ∂ν := by
  intro ν Y f
  let c₁ := (-45921 * b ^ 2 + 322110 * b * v - 632500 * v ^ 2) / 980
  let c₂ := (128151 * b ^ 2 - 648210 * b * v + 482400 * v ^ 2) / 1120
  let c₃ := (31401 * b ^ 2 + 102240 * b * v - 8100 * v ^ 2) / 320
  calc
    _ ≤ (1060737 * b ^ 2 + 31766180 * b * v - 87218300 * v ^ 2) / 1207360 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith only [sq_nonneg (b + v), sq_nonneg b, sq_nonneg v]
    _ = ∫ t, 0 * (t ^ 2) ^ 0 + c₁ * (t ^ 2) ^ 1 + c₂ * (t ^ 2) ^ 2 +
        c₃ * (t ^ 2) ^ 3 + 0 * (t ^ 2) ^ 4 ∂ν := by
      rw [self_wr_six_eval_4 a ha 0 c₁ c₂ c₃ 0]
      unfold c₁ c₂ c₃
      ring
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [f, Y, selfWRFourC, selfWRFourB, selfWRFourMoment, selfWRSixF,
        selfWRSixD, c₁, c₂, c₃]
      ring

private theorem wr_four_quartic (b v : ℝ) :
    let g₁ := (20781 * b ^ 2 - 125430 * b * v + 164400 * v ^ 2) / 448
    let g₂ := (7668 * b ^ 2 + 24345 * b * v - 4050 * v ^ 2) / 160
    4 / 693 * (g₁ + 10 / 13 * g₂) ^ 2 + 128 / 429429 * g₂ ^ 2 ≤
      selfWRSixR b (10 * v) * (4.2 * b ^ 2 + 11 * b * v + 60 * v ^ 2) := by
  intro g₁ g₂
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 7610521318400 by norm_num)
  have h : 0 ≤ 30112981505823 * b ^ 4 - 106160890589660 * b ^ 3 * v +
      842676368442700 * b ^ 2 * v ^ 2 - 11681543196564000 * b * v ^ 3 +
      71647855734680000 * v ^ 4 := by
    linarith only [sq_nonneg (b ^ 2 - 2 * b * v), sq_nonneg (b * v - 12 * v ^ 2),
      sq_nonneg (b ^ 2), sq_nonneg (b * v), sq_nonneg (v ^ 2)]
  refine h.trans_eq ?_
  unfold g₁ g₂ selfWRSixR
  ring

/-- The low polynomial and the projected squared norm of the odd source in (4B.3). -/
theorem self_wr_four_polynomial (a : 𝔼) (ha : ‖a‖ = 1) (b v : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 10 * v
    let X := fun t : ℝ => t ^ 2
    let C := fun t => selfWRFourC b Y (X t)
    let D := fun t => selfWRSixD b Y (X t)
    let F := fun t => selfWRSixF b Y (X t)
    let G := fun t => selfWRFourG b Y (X t)
    let R := selfWRSixR b Y
    0.84 * b ^ 2 + 26.3 * b * v - 74 * v ^ 2 ≤
      (∫ t, X t * (2 * C t * F t - D t) ∂ν) ∧
    (∫ t, X t * G t ^ 2 ∂ν) - 7 * (∫ t, X t * G t ∂ν) ^ 2 ≤
      R * (4.2 * b ^ 2 + 11 * b * v + 60 * v ^ 2) := by
  intro ν Y X C D F G R
  refine ⟨wr_four_low a ha b v, ?_⟩
  let g₀ := (-46329 * b ^ 2 + 371568 * b * v - 844000 * v ^ 2) / 1568
  let g₁ := (20781 * b ^ 2 - 125430 * b * v + 164400 * v ^ 2) / 448
  let g₂ := (7668 * b ^ 2 + 24345 * b * v - 4050 * v ^ 2) / 160
  refine (wr_four_projection a ha (selfWRFourG b Y) g₀ g₁ g₂ ?_).trans_le
    (wr_four_quartic b v)
  intro x
  dsimp only [Y, selfWRFourG, selfWRFourC, selfWRFourB, selfWRFourMoment, selfWRSixF,
    selfWRSixD, g₀, g₁, g₂]
  ring

end HarmonicMap
