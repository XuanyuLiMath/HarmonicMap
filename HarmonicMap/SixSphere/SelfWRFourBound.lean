module

public import HarmonicMap.SixSphere.SelfWRFourPoint
public import HarmonicMap.SixSphere.SelfWRFourIntegral
public import HarmonicMap.SixSphere.SelfWRFourTrace
public import HarmonicMap.SixSphere.SelfWRFourProjected
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import HarmonicMap.SixSphere.SelfEvenMoments

/-!
# Weak odd interaction with the trace

III.4B.4–6 of `main.tex`, (WR4) and (4B.4). Separate the
height mode of the odd trace before using the two projection
estimates and the simultaneous square completion.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem four_assemble {α l Z R T Q₀ τ E L N P H I V h₀ S D : ℝ}
    (hq : 0 ≤ Q₀) (hh : H ≤ 1.04 * I + 1.30 * h₀ ^ 2)
    (hd : -0.31 * l * R - l * T - 1.5 * L - 3.6 * R * E - 11 * N -
      (0.26 + 0.65 * l + 0.06) * Z ^ 2 ≤ D)
    (hp : 2 * α * P - Q₀ * H + V + D - (13.5 * N + 10 * τ * E + 8 * L) ≤ S) :
    2 * α * P - 0.31 * l * R - l * T - 1.04 * Q₀ * I - 1.30 * Q₀ * h₀ ^ 2 -
      9.5 * L - (10 * τ + 3.6 * R) * E + V - 24.5 * N - (0.26 + 0.65 * l + 0.06) * Z ^ 2 ≤ S := by
  linarith only [hd, hp, mul_le_mul_of_nonneg_left hh hq]


private theorem wr_four_height (a : 𝔼) (ha : ‖a‖ = 1) {H : ℝ → ℝ}
    (hH : ContinuousOn H (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Z := 7 * (∫ t, t * H t ∂ν)
    (∫ t, t * (H t - Z * t) ∂ν) = 0 := by
  intro ν Z
  have hi : Integrable (fun t => t * H t) ν := self_pair_integrable a ha (continuousOn_id.mul hH)
  have hj : Integrable (fun t : ℝ => t ^ 2) ν := self_pair_integrable a ha (continuousOn_id.pow 2)
  have he : (∫ t, t ^ 2 ∂ν) = 1 / 7 := by
    simpa using (show (∫ t, (t ^ 2) ^ 1 ∂ν) = 1 / 7 from
      ((self_even_moments a ha 1).2.1.trans (by norm_num)))
  calc
    _ = ∫ t, t * H t - Z * t ^ 2 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      ring
    _ = 0 := by
      rw [integral_sub hi (hj.const_mul Z), integral_const_mul, he]
      unfold Z
      ring

/-- (WR4) including the stronger weak-term accounting used by (4B.4). -/
theorem self_wr_four_bound (a : 𝔼) (ha : ‖a‖ = 1) (b v p α h₀ : ℝ) (hl : α ^ 2 ≤ 0.10)
    {f O h H : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (ho : ContinuousOn O (Icc (-1) 1))
    (hh : ContinuousOn h (Icc (-1) 1)) (hH : ContinuousOn H (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 10 * v
    let R := selfWRSixR b Y
    let x := fun t : ℝ => t ^ 2
    let r := fun t => Real.sqrt (1 - x t)
    let F := fun t => selfWRSixF b Y (x t)
    let A := fun t => selfWRSixA b Y (x t)
    let D := fun t => selfWRSixD b Y (x t)
    let U := fun t => selfWRU (x t)
    let m := selfWRFourMoment b Y
    let B := fun t => selfWRFourB b Y (x t)
    let l := α ^ 2
    let τ := R / (1 - 1.63 * l)
    let Q₀ := 1 + 7.90 * p ^ 2 + 27 * l
    let Hₑ := fun t => h₀ + h t
    let η := fun t => f t - F t
    let e := fun t => O t - α * t
    let Z := 7 * (∫ t, t * H t ∂ν)
    let X := fun t => H t - Z * t
    let Δ := fun t => H t - f t * O t - Hₑ t * H t
    let S := ∫ t, -D t * O t ^ 2 + 2 * α * t * B t * f t * O t +
      2 * r t * H t * (α * t * U t * f t - A t * O t) ∂ν
    let V := ∫ t, (7.90 * p ^ 2 - 1.6 * x t) * H t ^ 2 ∂ν
    let E := ∫ t, e t ^ 2 ∂ν
    let L := ∫ t, η t ^ 2 ∂ν
    let N := ∫ t, X t ^ 2 ∂ν
    let P := ∫ t, t * m * Δ t ∂ν
    let I := ∫ t, h t ^ 2 ∂ν
    let ξ := v - 0.2 * b
    let Q := 18 * (ξ + b / 2) ^ 2 - 7.5 * ξ ^ 2 - 3.90 * b ^ 2
    let T := min (88 * v ^ 2) (70 * v ^ 2 - Q)
    R ≤ 1 - 1.63 * l → (∀ᵐ t ∂ν, |H t| ≤ Hₑ t) →
    (∫ t, r t * h t ∂ν) = 0 → (∫ t, t * e t ∂ν) = 0 →
    (∫ t, η t ∂ν) = 0 → (∫ t, (t ^ 2 - 1 / 7) * η t ∂ν) = 0 →
    2 * α * P - 0.31 * l * R - l * T - 1.04 * Q₀ * I - 1.30 * Q₀ * h₀ ^ 2 -
      9.5 * L - (10 * τ + 3.6 * R) * E + V - 24.5 * N - (0.26 + 0.65 * l + 0.06) * Z ^ 2 ≤ S := by
  intro ν Y R x r F A D U m B l τ Q₀ Hₑ η e Z X Δ S V E L N P I ξ Q T
    hr hhe h₁ h₂ h₃ h₄
  let C := fun t => selfWRFourC b Y (x t)
  let M := fun t => selfWRFourM b Y (x t)
  let G := fun t => selfWRFourG b Y (x t)
  have ci : Continuous x := continuous_id.pow 2
  have cr : Continuous r := (continuous_const.sub ci).sqrt
  have ca : Continuous A := by unfold A selfWRSixA; fun_prop
  have cf : Continuous F := by unfold F selfWRSixF; fun_prop
  have cd : Continuous D := by unfold D selfWRSixD; fun_prop
  have cu : Continuous U := by unfold U selfWRU; fun_prop
  have cb : Continuous B := by unfold B selfWRFourB; fun_prop
  have cc : Continuous C := cb.add continuous_const
  have cm : Continuous M := (cu.mul cf).sub ca
  have cg : Continuous G := (cc.mul cf).sub cd
  have ch : ContinuousOn Hₑ (Icc (-1) 1) := continuousOn_const.add hh
  have cΔ : ContinuousOn Δ (Icc (-1) 1) := (hH.sub (hf.mul ho)).sub (ch.mul hH)
  have cη : ContinuousOn η (Icc (-1) 1) := hf.sub cf.continuousOn
  have ce : ContinuousOn e (Icc (-1) 1) := ho.sub (continuousOn_const.mul continuousOn_id)
  have cx : ContinuousOn X (Icc (-1) 1) := hH.sub (continuousOn_const.mul continuousOn_id)
  have hq : 0 ≤ Q₀ := by unfold Q₀ l; positivity
  have hlin := self_wr_four_projected a ha b v α Z hl ce cη cx h₂ (wr_four_height a ha hH) h₃ h₄
  have ht := (self_wr_four_trace a ha hh h₀ h₁).2
  refine four_assemble (α := α) hq ht hlin ?_
  refine self_wr_four_integral (ν := ν) α l Z Q₀ τ
    (self_pair_integrable a ha (f := fun t => t * m * Δ t) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => Hₑ t ^ 2) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => (7.90 * p ^ 2 - 1.6 * x t) * H t ^ 2) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => x t * (2 * C t * F t - D t)) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => x t * C t * η t) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => t * G t * e t) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => t * (r t * M t - m) * X t) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => x t * (r t * M t - m)) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => x t * r t * U t * η t) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => t * r t * A t * e t) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => X t ^ 2) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => e t ^ 2) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => η t ^ 2) (by fun_prop))
    (self_pair_integrable a ha (f := fun t => -D t * O t ^ 2 + 2 * α * t * B t * f t * O t +
      2 * r t * H t * (α * t * U t * f t - A t * O t)) (by fun_prop)) ?_
  filter_upwards [(self_angular_poles a ha).1, hhe] with t ht' ht''
  exact self_wr_four_point b v p α t (f t) (O t) (Hₑ t) (H t) (Δ t) Z
    (sub_nonneg.mp ht'.le) hl ht'' (by unfold Δ; ring) hr

end HarmonicMap
