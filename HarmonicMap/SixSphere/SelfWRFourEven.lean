module

public import HarmonicMap.Defs.SelfWRFour
public import HarmonicMap.SixSphere.SelfWRSixEval
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfG16Moment
import HarmonicMap.SixSphere.SelfWRFiveIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The even projection estimates in (4B.3)

III.4B.6, `main.tex` lines 14445–14491. For xrU₀ the square uses
ordinary moments and its two low projections use radius moments.
For xC the linear part disappears on projection off 1 and x.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wr_four_even_u (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let X := fun t : ℝ => t ^ 2
    let r := fun t => Real.sqrt (1 - X t)
    let q := fun t => X t - 1 / 7
    let f := fun t => X t * r t * selfWRU (X t)
    (∫ t, f t ^ 2 ∂ν) - (∫ t, f t ∂ν) ^ 2 - 147 / 4 * (∫ t, q t * f t ∂ν) ^ 2 ≤ 0.65 := by
  intro ν X r q f
  let M := 75 * Real.pi / 256
  let u : ℝ := 11249 / 410
  let w : ℝ := 13 / 8
  have hs : (∫ t, f t ^ 2 ∂ν) = 907781389 / 44378400 := by
    refine Eq.trans ?_ ((self_wr_six_eval_7 a ha 0 0 (u ^ 2) (2 * u * w - u ^ 2)
      (w ^ 2 - 2 * u * w) (-w ^ 2) 0 0).trans ?_)
    · apply integral_congr_ae
      filter_upwards [(self_angular_poles a ha).1] with t ht
      have hr : r t ^ 2 = 1 - X t := Real.sq_sqrt ht.le
      unfold f
      rw [mul_pow, mul_pow, hr]
      dsimp only [selfWRU, X, u, w]
      ring
    · unfold u w
      norm_num
  have hm : (∫ t, f t ∂ν) = M * (91591 / 26240) := by
    refine Eq.trans ?_ ((self_wr_five_integral a ha 0 u w 1 0).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [f, X, r, selfWRU, u, w]
      ring
    · unfold M u w
      ring
  have hq : (∫ t, q t * f t ∂ν) = M * (2041119 / 3673600) := by
    refine Eq.trans ?_ ((self_wr_five_integral a ha 0 u w (-1 / 7) 1).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [q, f, X, r, selfWRU, u, w]
      ring
    · unfold M u w
      ring
  have hM : 0.92038 ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (by norm_num) self_radial_reference_bounds.1.le 2
  rw [hs, hm, hq]
  linarith only [hM]

private theorem wr_four_even_quadratic (a : 𝔼) (ha : ‖a‖ = 1) (u w : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let X := fun t : ℝ => t ^ 2
    let q := fun t => X t - 1 / 7
    let g := fun t => X t * (u + w * X t)
    (∫ t, g t ^ 2 ∂ν) - (∫ t, g t ∂ν) ^ 2 - 147 / 4 * (∫ t, q t * g t ∂ν) ^ 2 =
      128 / 99099 * w ^ 2 := by
  intro ν X q g
  have hs : (∫ t, g t ^ 2 ∂ν) = u ^ 2 / 21 + 10 / 231 * u * w + 5 / 429 * w ^ 2 := by
    refine Eq.trans ?_ ((self_wr_six_eval_4 a ha 0 0 (u ^ 2) (2 * u * w) (w ^ 2)).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      unfold g X
      ring
    · ring
  have hm : (∫ t, g t ∂ν) = u / 7 + w / 21 := by
    refine Eq.trans ?_ ((self_wr_six_eval_4 a ha 0 u w 0 0).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      unfold g X
      ring
    · ring
  have hq : (∫ t, q t * g t ∂ν) = u / 21 + 5 / 231 * w - (u / 7 + w / 21) / 7 := by
    refine Eq.trans ?_ ((self_wr_six_eval_4 a ha 0 (-u / 7) (u - w / 7) w 0).trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      unfold q g X
      ring
    · ring
  rw [hs, hm, hq]
  ring

/-- Squared norms after removing the constant and quadratic modes of xrU₀ and xC. -/
theorem self_wr_four_even (a : 𝔼) (ha : ‖a‖ = 1) (b v : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let X := fun t : ℝ => t ^ 2
    let r := fun t => Real.sqrt (1 - X t)
    let q := fun t => X t - 1 / 7
    let f := fun t => X t * r t * selfWRU (X t)
    let g := fun t => X t * selfWRFourC b (10 * v) (X t)
    let V := fun u : ℝ → ℝ =>
      (∫ t, u t ^ 2 ∂ν) - (∫ t, u t ∂ν) ^ 2 - 147 / 4 * (∫ t, q t * u t ∂ν) ^ 2
    V f ≤ 0.65 ∧ V g ≤ (0.689 * |b| + 2.293 * |v|) ^ 2 := by
  intro ν X r q f g V
  refine ⟨wr_four_even_u a ha, ?_⟩
  let u := 843 / 28 * b - 750 / 7 * v
  let w := 19.125 * b + 63.75 * v
  have hg : g = fun t => X t * (u + w * X t) := by
    funext t
    dsimp only [g, u, w, selfWRFourC, selfWRFourB, selfWRFourMoment]
    ring
  rw [hg]
  refine (wr_four_even_quadratic a ha u w).trans_le ?_
  have hm := le_abs_self (b * v)
  rw [abs_mul] at hm
  unfold w
  linarith only [sq_abs b, sq_abs v, sq_nonneg b, sq_nonneg v, hm,
    mul_nonneg (abs_nonneg b) (abs_nonneg v)]

end HarmonicMap
