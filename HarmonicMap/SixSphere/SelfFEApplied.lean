module

public import HarmonicMap.SixSphere.SelfFEBound
public import HarmonicMap.SixSphere.SelfFEMass
public import HarmonicMap.SixSphere.SelfFEProjection
public import HarmonicMap.SixSphere.SelfFESquares
public import HarmonicMap.SixSphere.SelfZonalER
public import HarmonicMap.SixSphere.SelfWRLow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The even bound for profiles of signed height

III.5C.1–2 of `main.tex`. The residual is the original function minus
its unweighted quadratic projection. Apply (ER) to the original function
and use the Bessel bound on this residual.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem fe_deriv {F D : ℝ → ℝ} (m b : ℝ)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt F (D t / (1 - t ^ 2)) t) (t : ℝ)
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => F t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b))
      ((D t - 21 / 4 * t * (1 - t ^ 2) * b) / (1 - t ^ 2)) t := by
  have hs : 0 < 1 - t ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]
  have h := (((((hasDerivAt_id' t).pow 2).sub_const (1 / 7 : ℝ)).const_mul
    (21 / 8 : ℝ)).mul_const b).const_add m
  refine ((hd t ht).sub h).congr_deriv ?_
  norm_num
  field_simp
  ring

private theorem fe_energy (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    (∫ t, (8 + 18 * s t) * F t ^ 2 ∂ν) =
      8 * (∫ t, F t ^ 2 ∂ν) + 18 * (∫ t, s t * F t ^ 2 ∂ν) := by
  intro ν s
  have hs : Continuous s := continuous_const.sub (continuous_id.pow 2)
  have h₁ : Integrable (fun t => F t ^ 2) ν := self_pair_integrable a ha (hF.pow 2)
  have h₂ : Integrable (fun t => s t * F t ^ 2) ν :=
    self_pair_integrable a ha (hs.continuousOn.mul (hF.pow 2))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h₁.const_mul _) (h₂.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  ring

/-- The scalar form of (FE2) with the affine lower bound of (5C.1). -/
theorem self_fe_applied (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, F (-t) = F t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt F (D t / (1 - t ^ 2)) t)
    {d : ℝ} (hp : 0.01 ≤ d) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let m := ∫ t, F t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * F t ∂ν)
    let v := m + 0.2 * b
    let f := fun t => F t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b)
    let g := fun t => D t - 21 / 4 * t * s t * b
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) * b
    let Δ := ∫ t, s t * (F t - P t) ^ 2 ∂ν
    (selfFEValue d + 0.011) * b ^ 2 + 0.65 * v ^ 2 + (-0.26 + 45.53 / 7 - 7.1) * b * v ≤
      6.3536 * (∫ t, D t ^ 2 ∂ν) + 1.14 * (∫ t, s t * D t ^ 2 ∂ν) -
      96.55 * (∫ t, F t ^ 2 ∂ν) + 45.53 * ((∫ t, F t ^ 2 ∂ν) - (∫ t, s t * F t ^ 2 ∂ν)) -
      (-90.7 * m ^ 2 + 7.1 * m * b - 3.36 * b ^ 2) +
      d * (∫ t, g t ^ 2 / s t ∂ν) - 36 * Δ -
      (4.2 * (∫ t, f t ^ 2 ∂ν) + 10 * (∫ t, s t * f t ^ 2 ∂ν)) := by
  intro ν s m b v f g P Δ
  have hf : ContinuousOn f (Icc (-1) 1) := by unfold f; fun_prop
  have hg : ContinuousOn g (Icc (-1) 1) := by unfold g s; fun_prop
  have hev : ∀ t ∈ Icc (-1) 1, f (-t) = f t := by
    intro t ht
    simp only [f, he t ht, neg_sq]
  obtain ⟨h₂, hf₀, hf₂, hh⟩ := self_fe_projection a ha hF
  obtain ⟨hm, hs, L, hl, hL⟩ := self_fe_mass a ha hf hg hev (fe_deriv m b hd) hf₀ hf₂
  obtain ⟨h₀, _, hb, hn⟩ := self_wr_low a ha hF
  rw [h₀, hb] at hn
  obtain ⟨hΔ, ht⟩ := self_zonal_er a ha hF hD he hd
  have hr := (self_even_projection a ha hF).2.2.2.2.1
  rw [fe_energy a ha hF] at ht
  exact self_fe_bound hp h₂ hf₂ hh hm hs hl hL hΔ ht hn hr rfl (self_fe_squares a ha hF hD hd)

end HarmonicMap
