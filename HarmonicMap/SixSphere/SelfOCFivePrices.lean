module

public import HarmonicMap.SixSphere.SelfOHOne
public import HarmonicMap.SixSphere.SelfOCFiveContinuous
public import HarmonicMap.SixSphere.SelfAKFrame
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integrating the odd angular prices

III.5E.2 of `main.tex`. Apply the trace result to the signed
first matrix before including the symmetric and skew prices.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- A zero-mean correction does not change the signed integral of the interaction. -/
theorem self_oc_five_integrate {ν : Measure ℝ} {I Z A B C T M : ℝ → ℝ}
    (iI : Integrable I ν) (iZ : Integrable Z ν) (iA : Integrable A ν)
    (iB : Integrable B ν) (iC : Integrable C ν) (iM : Integrable M ν)
    (hz : (∫ t, Z t ∂ν) = 0) {q n h d : ℝ}
    (ht : h * (∫ t, C t ∂ν) ≤ ∫ t, T t ∂ν)
    (hp : ∀ᵐ t ∂ν, |I t - Z t| ≤ q * A t + n * B t + h * C t + d * M t) :
    |∫ t, I t ∂ν| ≤ q * (∫ t, A t ∂ν) + n * (∫ t, B t ∂ν) +
      (∫ t, T t ∂ν) + d * (∫ t, M t ∂ν) := by
  have i₁ : Integrable (fun t => q * A t + n * B t) ν := (iA.const_mul _).add (iB.const_mul _)
  have i₂ : Integrable (fun t => q * A t + n * B t + h * C t) ν := i₁.add (iC.const_mul _)
  have i₃ : Integrable (fun t => q * A t + n * B t + h * C t + d * M t) ν :=
    i₂.add (iM.const_mul _)
  have hI : (∫ t, I t - Z t ∂ν) = ∫ t, I t ∂ν := by rw [integral_sub iI iZ, hz, sub_zero]
  rw [← hI]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (iI.sub iZ).abs i₃ hp).trans ?_)
  rw [integral_add i₂ (iM.const_mul _), integral_add i₁ (iC.const_mul _),
    integral_add (iA.const_mul _) (iB.const_mul _)]
  simp only [integral_const_mul]
  exact add_le_add (add_le_add le_rfl ht) le_rfl

/-- All three integrated prices use the odd part of the original first matrix. -/
theorem self_oc_five_prices (a : 𝔼) (ha : ‖a‖ = 1)
    {O E : ℝ → 𝕄} (co : ContinuousOn O (Icc (-1) 1)) (ce : ContinuousOn E (Icc (-1) 1))
    (ho : ∀ t ∈ Icc (-1) 1, O (-t) = -O t)
    (dO : ∀ t ∈ Ioo (-1) 1, HasDerivAt O ((1 - t ^ 2)⁻¹ • E t) t) {g : ℝ} (hg : 0 ≤ g) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let h := 0.018 + 0.013 * min g 3
    let A := fun t => 5 / 36 * (‖selfOCFiveSB t (r t) (O t) (E t)‖ ^ 2 / 20 +
      ‖selfOCFiveSV t (r t) (O t) (E t)‖ ^ 2 / 280)
    let B := fun t => 1 / 12 * (‖selfOCFiveNB t (r t) (O t) (E t)‖ ^ 2 / 20 +
      ‖selfOCFiveNV t (r t) (O t) (E t)‖ ^ 2 / 280)
    let H := fun t => selfAKTrace (O t)
    let c := 7 * (∫ t, t * H t ∂ν)
    let R := fun t => H t - c * t
    let K := fun t => selfAKTrace (E t) - s t * dslope H 0 t
    let T := fun t => (6.3536 + 1.14 * s t) * K t ^ 2 + 0.60 * g * (K t ^ 2 / s t) +
      (selfOHW (r t) - 1 + 2.68 * g) * H t ^ 2 - 24.5 * R t ^ 2 - 2.26 * c ^ 2 * t ^ 2
    let C := fun t => (selfOHB (r t) * H t - 10 * t * (19 - 6 * r t ^ 2) * K t -
        487 * c * t) ^ 2 / 720 + (selfOHV (r t) * H t - 160 * t * K t + 1155 * c * t) ^ 2 / 10080
    H 0 = 0 ∧ Integrable A ν ∧ Integrable B ν ∧ Integrable C ν ∧ Integrable T ν ∧
      h * (∫ t, C t ∂ν) ≤ ∫ t, T t ∂ν := by
  intro ν s r h A B H c R K T C
  obtain ⟨cs, cs', cn, cn', ch, ce'⟩ := self_oc_five_continuous co ce
  have iA : Integrable A ν := self_pair_integrable a ha
    (continuousOn_const.mul (((cs.norm.pow 2).div_const _).add ((cs'.norm.pow 2).div_const _)))
  have iB : Integrable B ν := self_pair_integrable a ha
    (continuousOn_const.mul (((cn.norm.pow 2).div_const _).add ((cn'.norm.pow 2).div_const _)))
  obtain ⟨_, _, L, -, -, hL⟩ := self_ak_frame_maps
  have he : ∀ t ∈ Icc (-1) 1, H (-t) = -H t := by
    intro t ht
    unfold H
    rw [← hL, ho t ht, map_neg]
  have h₀ : H 0 = 0 := by
    have ht := he 0 (by norm_num)
    rw [neg_zero] at ht
    linarith only [ht]
  have dh (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt H (selfAKTrace (E t) / (1 - t ^ 2)) t := by
    have hl := L.hasFDerivAt.comp_hasDerivAt t (dO t ht)
    unfold H
    rw [← hL]
    have hm : L ((1 - t ^ 2)⁻¹ • E t) = L (E t) / (1 - t ^ 2) := by
      rw [L.map_smul, smul_eq_mul, div_eq_inv_mul]
    exact hl.congr_deriv hm
  exact ⟨h₀, iA, iB, self_oh_one a ha ch ce' he dh hg⟩

end HarmonicMap
