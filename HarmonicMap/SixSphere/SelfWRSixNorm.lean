module

public import HarmonicMap.SixSphere.SelfWRSixPairings
import HarmonicMap.SixSphere.SelfWRFiveResidual
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The projected norm of the linear multiplier

III.4B.1 and III.4B.3, `main.tex` lines 14170–14181 and 14265–14308.
Test the pairing estimate against the residual of the multiplier itself.
The two vanishing moments identify the pairing with its squared norm.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The projected squared norm bound in (WR6), with the weighted mean inserted. -/
theorem self_wr_six_norm (a : 𝔼) (ha : ‖a‖ = 1) (b Y : ℝ)
    (hr : 0 < selfWRSixR b Y) (hr' : selfWRSixR b Y ≤ 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun t : ℝ => selfWRSixA b Y (t ^ 2)
    let C := ∫ t, selfWRSixW (t ^ 2) * A t * selfWRSixF b Y (t ^ 2) ∂ν
    let c := C / (25 / 28)
    let K := fun t : ℝ => selfWRSixK b Y c (t ^ 2)
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    let m := ∫ t, K t ∂ν
    let d := 14 * (∫ t, q t * K t ∂ν)
    let η := fun t => K t - (m + 21 / 8 * q t * d)
    (∫ t, η t ^ 2 ∂ν) ≤ 0.07 * b ^ 2 + 0.215 * Y ^ 2 := by
  intro ν A C c K q m d η
  have hk : ContinuousOn K (Icc (-1) 1) := by
    unfold K selfWRSixK selfWRSixL selfWRSixD selfWRSixA selfWRSixF selfWRSixW
    fun_prop
  obtain ⟨hη, hm, hx⟩ := self_wr_five_residual a ha hk
  change ContinuousOn η (Icc (-1) 1) at hη
  change (∫ t, η t ∂ν) = 0 at hm
  change (∫ t, q t * η t ∂ν) = 0 at hx
  let E := ∫ t, η t ^ 2 ∂ν
  have he : (∫ t, K t * η t ∂ν) = E := by
    have cq : ContinuousOn q (Icc (-1) 1) := (continuousOn_id.pow 2).sub continuousOn_const
    have i₁ : Integrable η ν := self_pair_integrable a ha hη
    have i₂ : Integrable (fun t => q t * η t) ν := self_pair_integrable a ha (cq.mul hη)
    have i₃ : Integrable (fun t => η t ^ 2) ν := self_pair_integrable a ha (hη.pow 2)
    have i₄ : Integrable (fun t => m * η t + 21 / 8 * d * (q t * η t)) ν :=
      (i₁.const_mul _).add (i₂.const_mul _)
    calc
      _ = ∫ t, η t ^ 2 + (m * η t + 21 / 8 * d * (q t * η t)) ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [η]
        ring
      _ = E := by
        rw [integral_add i₃ i₄, integral_add (i₁.const_mul _) (i₂.const_mul _)]
        simp only [integral_const_mul, hm, hx, mul_zero, add_zero, E]
  have hp : (∫ t, K t * η t ∂ν) ^ 2 ≤ (0.07 * b ^ 2 + 0.215 * Y ^ 2) * E :=
    (self_wr_six_pairings a ha b Y hη hr hr' hm hx).2
  rw [he, sq] at hp
  by_cases h : 0 < E
  · exact (mul_le_mul_iff_left₀ h).mp hp
  · exact (le_of_not_gt h).trans (by positivity)

end HarmonicMap
