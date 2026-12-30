module

public import HarmonicMap.SixSphere.SelfLECommon
public import HarmonicMap.Defs.SelfLG
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The integral estimate common to the three rows

III.6B.1 and III.6C.1 of `main.tex`. Apply (6B.1) to the derivative
term after summing the two columns.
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


private theorem lg_bound_finish {H K L M X E m α : ℝ}
    (hp : (H + K / 14) / m + α * L ≤ M + α * X)
    (hx : X ≤ 8.30 * E + L) (hα : 0 ≤ α) :
    (H + K / 14) / m ≤ 8.30 * α * E + M := by
  linarith only [hp, mul_le_mul_of_nonneg_left hx hα]

/-- The common integral step of (EV2) on one scalar entry. -/
theorem self_lg_bound (a : 𝔼) (ha : ‖a‖ = 1) (m α : ℝ)
    {W D H K P : ℝ → ℝ} (hα : 0 ≤ α)
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t)
    (hh : ContinuousOn H (Icc (-1) 1)) (hk : ContinuousOn K (Icc (-1) 1))
    (hp : Continuous P) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let B := fun t => 6.3536 + 1.14 * s t
    let E := (∫ t, B t * D t ^ 2 ∂ν) - 50.2 * (∫ t, W t ^ 2 ∂ν) -
      13.5 * (∫ t, s t * W t ^ 2 ∂ν)
    let R := fun t : ℝ => 25 / 9 * ((13 + 6 * t ^ 2) ^ 2 / 20 + 256 / 280)
    (∫ t, Real.sqrt (s t) * W t ∂ν) = 0 →
    (∀ t, 0 ≤ s t → (H t + K t / 14) / m + α * (selfLGL (t ^ 2) * W t ^ 2) ≤
      P (t ^ 2) * W t ^ 2 + α * (t ^ 2 * R t * D t ^ 2)) →
      ((∫ t, H t ∂ν) + (∫ t, K t ∂ν) / 14) / m ≤
        8.30 * α * E + ∫ t, P (t ^ 2) * W t ^ 2 ∂ν := by
  intro ν s B E R h₀ h
  let L := fun t => selfLGL (t ^ 2) * W t ^ 2
  let M := fun t => P (t ^ 2) * W t ^ 2
  let X := fun t => t ^ 2 * R t * D t ^ 2
  have iH : Integrable H ν := self_pair_integrable a ha hh
  have iK : Integrable K ν := self_pair_integrable a ha hk
  have iL : Integrable L ν := self_pair_integrable a ha (by unfold L selfLGL; fun_prop)
  have iM : Integrable M ν := self_pair_integrable a ha (by unfold M; fun_prop)
  have iX : Integrable X ν := self_pair_integrable a ha (by unfold X R; fun_prop)
  have iJ : Integrable (fun t => (H t + K t / 14) / m) ν := (iH.add (iK.div_const _)).div_const _
  have hv : (∫ t, (H t + K t / 14) / m + α * L t ∂ν) ≤ ∫ t, M t + α * X t ∂ν := by
    refine integral_mono_ae (iJ.add (iL.const_mul _)) (iM.add (iX.const_mul _)) ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact h t ht.le
  rw [integral_add iJ (iL.const_mul _), integral_add iM (iX.const_mul _),
    integral_div, integral_add iH (iK.div_const _), integral_div,
    integral_const_mul, integral_const_mul] at hv
  exact lg_bound_finish hv (self_le_common a ha hw hD he hd h₀).2 hα

end HarmonicMap
