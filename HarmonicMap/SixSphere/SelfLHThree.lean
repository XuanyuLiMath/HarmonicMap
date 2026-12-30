module

public import HarmonicMap.SixSphere.SelfLHCost
public import HarmonicMap.SixSphere.SelfLHRemove
public import HarmonicMap.SixSphere.SelfLHYoung
import Mathlib.Tactic.FunProp

/-!
# The high mean paired with the angular quadratic

III.6B.1 of `main.tex`. Use the gap after projection and the
normalized angular multiplier to get the coefficient 1.406 in (EV3).
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Estimate (EV3) with all moments and derivatives of the given profiles. -/
theorem self_lh_three (a : 𝔼) (ha : ‖a‖ = 1) (S : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0)
    {F : ℝ → 𝔽} {B T : ℝ → 𝓑} {τ : ℝ} (hτ : 0 < τ)
    (hf : ContinuousOn F (Icc (-1) 1)) (hb : ContinuousOn B (Icc (-1) 1))
    (ht : ContinuousOn T (Icc (-1) 1))
    (hm : ∀ t k, B t k ∈ sphericalHarmonic 5 2)
    (hm' : ∀ t k, T t k ∈ sphericalHarmonic 5 2)
    (he : ∀ t ∈ Icc (-1) 1, B (-t) = B t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt B ((1 - t ^ 2)⁻¹ • T t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    (∀ z : 𝔽, (∫ t, ⟪z, F t⟫ ∂ν) = 0 ∧ (∫ t, (t ^ 2 - 1 / 7) * ⟪z, F t⟫ ∂ν) = 0) →
      |∫ t, selfLCHigh S (F t) t (B t) ∂ν| ≤
        1.406 * p ^ 2 / τ * (∫ t, ‖F t‖ ^ 2 ∂ν) + τ * selfLHCost ν B T := by
  intro ν p ho
  let Y := fun t k => selfLHRem ν (fun z => B z k) t
  let M := fun t => ∑ k, ‖Y t k‖ ^ 2
  have iF : Integrable (fun t => ‖F t‖ ^ 2) ν := self_pair_integrable a ha (hf.norm.pow 2)
  have iM : Integrable M ν := self_pair_integrable a ha (continuousOn_finsetSum _ fun k _ =>
    (self_lh_continuous ν (continuousOn_pi.mp hb k)).norm.pow 2)
  obtain ⟨iJ, hJ⟩ := self_lh_remove a ha S hf hb ho
  have h := self_lh_cost a ha hb ht hm hm' he hd
  rw [hJ]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hτ.le))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (iF.const_mul _) ((iM.const_mul _).const_mul _)]
  exact abs_integral_le_integral_abs.trans
    (integral_mono iJ.abs ((iF.const_mul _).add ((iM.const_mul _).const_mul _))
      fun t => self_lh_young S hs hz (F t) (Y t) hτ)

end HarmonicMap
