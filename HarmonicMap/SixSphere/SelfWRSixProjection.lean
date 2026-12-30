module

public import HarmonicMap.SixSphere.SelfWRLow
import HarmonicMap.Analysis.IntegralCauchySchwarz
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring

/-!
# The projected pairing in (WR6)

III.4B.3, `main.tex` lines 14267–14283. Subtract the degree zero
and degree two components before applying Cauchy–Schwarz. Their
contributions to the pairing vanish by the two moment conditions.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The squared pairing with a residual is controlled by the projected norm in (WR6). -/
theorem self_wr_six_projection (a : 𝔼) (ha : ‖a‖ = 1) {f η : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hη : ContinuousOn η (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    let V := (∫ t, f t ^ 2 ∂ν) - (∫ t, f t ∂ν) ^ 2 - 147 / 4 * (∫ t, q t * f t ∂ν) ^ 2
    (∫ t, η t ∂ν) = 0 → (∫ t, q t * η t ∂ν) = 0 →
      (∫ t, f t * η t ∂ν) ^ 2 ≤ V * (∫ t, η t ^ 2 ∂ν) := by
  intro ν q V hm hx
  let m := ∫ t, f t ∂ν
  let b := 14 * (∫ t, q t * f t ∂ν)
  let g := fun t => f t - (m + 21 / 8 * q t * b)
  have cq : ContinuousOn q (Icc (-1) 1) := (continuousOn_id.pow 2).sub continuousOn_const
  have cg : ContinuousOn g (Icc (-1) 1) :=
    hf.sub (continuousOn_const.add ((continuousOn_const.mul cq).mul continuousOn_const))
  have hv : (∫ t, g t ^ 2 ∂ν) = V := by
    obtain ⟨h₀, -, hs, hr⟩ := self_wr_low a ha hf
    rw [h₀, hs] at hr
    refine hr.trans ?_
    dsimp only [V, q, ν]
    ring
  have hp : (∫ t, g t * η t ∂ν) = ∫ t, f t * η t ∂ν := by
    have i₁ : Integrable (fun t => f t * η t) ν := self_pair_integrable a ha (hf.mul hη)
    have i₂ : Integrable η ν := self_pair_integrable a ha hη
    have i₃ : Integrable (fun t => q t * η t) ν := self_pair_integrable a ha (cq.mul hη)
    have i₄ : Integrable (fun t => m * η t + (21 / 8 * b) * (q t * η t)) ν :=
      (i₂.const_mul _).add (i₃.const_mul _)
    calc
      _ = ∫ t, f t * η t - (m * η t + (21 / 8 * b) * (q t * η t)) ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [g]
        ring
      _ = _ := by
        rw [integral_sub i₁ i₄, integral_add (i₂.const_mul _) (i₃.const_mul _)]
        simp only [integral_const_mul, hm, hx, mul_zero, add_zero, sub_zero]
  rw [← hp, ← hv]
  exact sq_integral_le_of_sq_le (self_pair_integrable a ha (cg.mul hη))
    (self_pair_integrable a ha (cg.pow 2)) (self_pair_integrable a ha (hη.pow 2))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) fun t => (mul_pow (g t) (η t) 2).le

end HarmonicMap
