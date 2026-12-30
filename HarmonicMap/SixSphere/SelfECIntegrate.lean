module

public import HarmonicMap.SixSphere.SelfECRadial
public import HarmonicMap.SixSphere.SelfECPairIntegrable
public import HarmonicMap.SixSphere.SelfAngularL2Matrix
public import HarmonicMap.Defs.SelfAKDiagonal
import HarmonicMap.SixSphere.SelfAngularL2
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Integrating the translated angular pair

III.5G.1 of `main.tex`. Use the two explicit costs of (EC3) and
keep the negative sign of the translation in (EC1).
-/

open MeasureTheory Metric Matrix Finset Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓛" => Lp ℝ 2 σ

local notation "𝓑" => (Fin 6 → 𝓛)

/-- Integrate the comparison on the open interval against the signed height law. -/
theorem self_ec_integrate (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) (p : ℝ)
    (S₀ : 𝕄) {S P : ℝ → 𝕄} {B T D₀ : ℝ → 𝓑} {Q : ℝ → ℝ}
    (hs : ContinuousOn S (Icc (-1) 1)) (hp : ContinuousOn P (Icc (-1) 1))
    (hb : ContinuousOn B (Icc (-1) 1)) (ht : ContinuousOn T (Icc (-1) 1))
    (hd : ContinuousOn D₀ (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let M := fun z => (51.8925 * r z - 4.7175 * r z ^ 3) • b +
      ((-298.03125) * r z + 27.09375 * r z ^ 3) • v
    let L := fun z => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B z k))
    let A := fun z => 0.30 * (∑ k, ‖T z k‖ ^ 2) +
      3.1 * ((∑ k, ‖B z k‖ ^ 2) - 0.5 * ‖L z‖ ^ 2)
    let I := fun z D => selfPairLeft 2 z 0 (J z) (M z) (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) (B z) D (T z)
    let Γ := fun z => (54 * Real.sqrt 3 / 2 - (Real.sqrt 3 / 4) * selfAKRatio z) / 150
    let γ := fun z => -Real.sqrt 3 / 600 * selfAKRatio z
    let U := fun z => Γ z • S₀ + γ z • (S z - S₀)
    let C := fun z k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower (U z) w k)
    let E := fun z => 0.494 * p ^ 2 * Real.sqrt g * ‖P z‖ ^ 2 +
      (1.60 * g / (1 - z ^ 2) + 0.80) * A z
    let I₀ := fun z => I z (D₀ z)
    let I₁ := fun z => I z (C z)
    Integrable (fun z => r z * Q z) ν →
    (∀ z ∈ Icc (-1 : ℝ) 1, 0 < 1 - z ^ 2 → -I₁ z - E z ≤ r z * Q z + I₀ z) →
    Integrable I₁ ν ∧ Integrable E ν ∧ Integrable I₀ ν ∧
      -(∫ z, I₁ z ∂ν) - (∫ z, E z ∂ν) ≤ (∫ z, r z * Q z ∂ν) + ∫ z, I₀ z ∂ν := by
  intro ν r g J M L A I Γ γ U C E I₀ I₁ hq h
  have cU : ContinuousOn U (Icc (-1) 1) := by
    have hΓ : ContinuousOn Γ (Icc (-1) 1) := by unfold Γ selfAKRatio; fun_prop
    have hγ : ContinuousOn γ (Icc (-1) 1) := by unfold γ selfAKRatio; fun_prop
    exact (hΓ.smul continuousOn_const).add (hγ.smul (hs.sub continuousOn_const))
  have cC : ContinuousOn C (Icc (-1) 1) :=
    (self_angular_l2_projection (F := fun z => selfAKLower (U z))
      (self_angular_l2_lower cU) 3).1
  have i₁ : Integrable I₁ ν := self_ec_pair_integrable a ha 2 0 b v hb cC ht
  have i₀ : Integrable I₀ ν := self_ec_pair_integrable a ha 2 0 b v hb hd ht
  have ie : Integrable E ν :=
    ((self_pair_integrable a ha (hp.norm.pow 2)).const_mul _).add (self_ec_quadratic a ha g hb ht)
  refine ⟨i₁, ie, i₀, ?_⟩
  have ineg : Integrable (fun z => -I₁ z) ν := i₁.neg
  rw [← integral_neg, ← integral_sub ineg ie, ← integral_add hq i₀]
  refine integral_mono_ae (ineg.sub ie) (hq.add i₀) ?_
  filter_upwards [(self_angular_poles a ha).1] with z hz
  exact h z ⟨by nlinarith, by nlinarith⟩ hz

end HarmonicMap
