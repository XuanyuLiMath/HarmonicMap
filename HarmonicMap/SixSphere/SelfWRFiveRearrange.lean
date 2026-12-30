module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Separating the trace cost from the even weak pairing

III.4B.1, `main.tex` lines 14132–14173. The zero radius moment
allows the shift by a constant inside the mixed term.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μₛ" => sphereMeasure 𝔼

/-- The two mixed integrals in (WR5) with the cost isolated. -/
theorem self_wr_five_rearrange (a : 𝔼) (ha : ‖a‖ = 1) (b Y c h₀ : ℝ)
    {η h : ℝ → ℝ} (hη : ContinuousOn η (Icc (-1) 1)) (hh : ContinuousOn h (Icc (-1) 1)) :
    let ν := (μₛ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let A := fun t : ℝ => selfWRSixA b Y (t ^ 2)
    let D := fun t : ℝ => selfWRSixD b Y (t ^ 2)
    let F := fun t : ℝ => selfWRSixF b Y (t ^ 2)
    let f := fun t => F t + η t
    (∫ t, r t * h t ∂ν) = 0 →
      2 * (1 - h₀) * (∫ t, r t * A t * F t ∂ν) + 2 * (1 - h₀) * (∫ t, r t * A t * η t ∂ν) -
        (∫ t, D t * f t ^ 2 + 2 * r t * h t * (A t * f t - c) ∂ν) =
      2 * (∫ t, r t * A t * (1 - (h₀ + h t)) * f t ∂ν) - (∫ t, D t * f t ^ 2 ∂ν) := by
  intro ν r A D F f hzh
  have hr : ContinuousOn r (Icc (-1) 1) := by unfold r; fun_prop
  have hA : ContinuousOn A (Icc (-1) 1) := by unfold A selfWRSixA; fun_prop
  have hD : ContinuousOn D (Icc (-1) 1) := by unfold D selfWRSixD; fun_prop
  have hF : ContinuousOn F (Icc (-1) 1) := by unfold F selfWRSixF; fun_prop
  have hf : ContinuousOn f (Icc (-1) 1) := hF.add hη
  let P := fun t => r t * A t * (1 - (h₀ + h t)) * f t
  let G := fun t => D t * f t ^ 2
  let M := fun t => 2 * (1 - h₀) * (r t * A t * F t)
  let N := fun t => 2 * (1 - h₀) * (r t * A t * η t)
  let Q := fun t => 2 * c * (r t * h t)
  have ip : Integrable (fun t => 2 * P t) ν :=
    self_pair_integrable a ha (by unfold P; fun_prop)
  have ig : Integrable G ν := self_pair_integrable a ha (hD.mul (hf.pow 2))
  have im : Integrable M ν := self_pair_integrable a ha (by unfold M; fun_prop)
  have iN : Integrable N ν := self_pair_integrable a ha (by unfold N; fun_prop)
  have iq : Integrable Q ν := self_pair_integrable a ha (by unfold Q; fun_prop)
  have he : (∫ t, D t * f t ^ 2 + 2 * r t * h t * (A t * f t - c) ∂ν) =
      (∫ t, G t ∂ν) + (∫ t, M t ∂ν) + (∫ t, N t ∂ν) - (∫ t, 2 * P t ∂ν) -
        (∫ t, Q t ∂ν) := by
    calc
      _ = ∫ t, G t + M t + N t - 2 * P t - Q t ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only [G, M, N, P, Q, f]
        ring
      _ = _ := by
        have h₁ := integral_sub (((ig.add im).add iN).sub ip) iq
        have h₂ := integral_sub ((ig.add im).add iN) ip
        have h₃ := integral_add (ig.add im) iN
        simp only [Pi.sub_apply, Pi.add_apply] at h₁ h₂ h₃
        rw [h₁, h₂, h₃, integral_add ig im]
  rw [he]
  unfold M N Q P G
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hzh]
  ring

end HarmonicMap
