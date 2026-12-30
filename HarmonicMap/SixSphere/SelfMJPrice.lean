module

public import HarmonicMap.Defs.SelfMJ
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Lower bound for a varying potential

III.6B.4 and III.7C.1 of `main.tex`. Put all three charges on the
same squared profile before the pointwise comparison.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- A constant lower bound after subtracting three potential charges. -/
theorem self_mj_price (a : 𝔼) (ha : ‖a‖ = 1) {W V P Q S : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (hp : Continuous P) (hq : Continuous Q) (hs : Continuous S)
    (i j k c m : ℝ)
    (hb : ∀ t : ℝ, 0 ≤ 1 - t ^ 2 →
      m ≤ V t - i * P (t ^ 2) - j * Q (t ^ 2) - k * S (t ^ 2) - c) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (m + c) * (∫ t, W t ^ 2 ∂ρ) + i * selfMJMass ρ P W + j * selfMJMass ρ Q W +
      k * selfMJMass ρ S W ≤ ∫ t, V t * W t ^ 2 ∂ρ := by
  intro ρ
  have i₀ : Integrable (fun t => (m + c) * W t ^ 2) ρ :=
    self_pair_integrable a ha (by fun_prop)
  have i₁ : Integrable (fun t => i * (P (t ^ 2) * W t ^ 2)) ρ :=
    self_pair_integrable a ha (by fun_prop)
  have i₂ : Integrable (fun t => j * (Q (t ^ 2) * W t ^ 2)) ρ :=
    self_pair_integrable a ha (by fun_prop)
  have i₃ : Integrable (fun t => k * (S (t ^ 2) * W t ^ 2)) ρ :=
    self_pair_integrable a ha (by fun_prop)
  have i₄ : Integrable (fun t => V t * W t ^ 2) ρ :=
    self_pair_integrable a ha (by fun_prop)
  unfold selfMJMass
  simp only [← integral_const_mul]
  rw [← integral_add i₀ i₁, ← integral_add (i₀.fun_add i₁) i₂,
    ← integral_add ((i₀.fun_add i₁).fun_add i₂) i₃]
  apply integral_mono_ae (((i₀.fun_add i₁).fun_add i₂).fun_add i₃) i₄
  filter_upwards [(self_angular_poles a ha).1] with t ht
  linarith only [mul_le_mul_of_nonneg_right (hb t ht.le) (sq_nonneg (W t))]

end HarmonicMap
