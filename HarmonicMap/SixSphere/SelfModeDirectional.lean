module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeCoefficients
import HarmonicMap.SixSphere.SelfModeAxis
import HarmonicMap.SixSphere.SelfModeProduct
import HarmonicMap.SixSphere.SelfModeSymmetric
import HarmonicMap.SixSphere.SelfModeFormIntegral
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.Ring

/-!
# Adjacent angular pairings in a fixed direction

III.2C.3, `main.tex` lines 11336–11380. Transfer the signed identity
to L² and extend both coefficients in (2C.4) by linearity from the
coordinate directions to arbitrary ambient vectors.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



/-- Signed identity for the coefficient pairings of two smooth rotation modes. -/
theorem self_mode_signed_pair {b c : Fin 6 → 𝓛} {ρ τ : ℝ}
    (hb : ∃ B : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt B) {0}ᶜ ∧
      (∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k) ∧ ∀ η : 𝕋, currentOperator B η = ρ • B η)
    (hc : ∃ C : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt C) {0}ᶜ ∧
      (∀ k, ⇑(c k) =ᵐ[σ] fun η => C η k) ∧ ∀ η : 𝕋, currentOperator C η = τ • C η)
    (a : 𝔽) :
    (τ - ρ) * selfModeProduct a b c =
      ⟪selfModeContract c, selfModeAxis a b⟫ - ⟪selfModeContract b, selfModeAxis a c⟫ := by
  obtain ⟨B, hB, hb, hρ⟩ := hb
  obtain ⟨C, hC, hc, hτ⟩ := hc
  rw [selfModeProduct, ← self_mode_product hb hc a,
    self_mode_axis_pair hc hb, self_mode_axis_pair hb hc]
  exact self_mode_signed hB hC ρ τ hρ hτ a

/-- The angular product is linear in the chosen direction. -/
theorem self_mode_product_sum (a : 𝔽) (b c : Fin 6 → 𝓛) :
    selfModeProduct a b c = ∑ k, a k * selfModeProduct (EuclideanSpace.single k 1) b c := by
  have he (j : Fin 6) : sphereMul 5 a (b j) =
      ∑ k, a k • sphereMul 5 (EuclideanSpace.single k 1) (b j) := by
    rw [← self_mode_contract_axial]
    simp only [selfModeContract, selfModeAxial, map_smul]
  unfold selfModeProduct
  simp only [he, sum_inner, real_inner_smul_left, mul_sum]
  rw [sum_comm]

private theorem directional
    (b c : Fin 6 → 𝓛) (r : ℝ) (t : Fin 6 → ℝ)
    (h : ∀ k, ⟪selfModeContract b, c k⟫ = r * t k) (a : 𝔽) :
    ⟪selfModeContract b, selfModeAxis a c⟫ = r * ∑ k, a k * t k := by
  rw [selfModeAxis, inner_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, h, mul_left_comm]

/-- Equation (2C.4) with arbitrary normalization and an arbitrary direction. -/
theorem self_mode_directional (i : ℕ) {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1))
    (hψ : ψ ∈ sphericalHarmonic 5 i) (a : 𝔽) (r s : ℝ) :
    let b := selfModeEmbed i r φ
    let c := selfModeEmbed (i + 1) s ψ
    ⟪selfModeContract b, selfModeAxis a c⟫ =
        (((i : ℝ) + 1) * (i + 2) / 2) * selfModeProduct a b c ∧
      ⟪selfModeContract c, selfModeAxis a b⟫ =
        (((i : ℝ) + 3) * (i + 4) / 2) * selfModeProduct a b c := by
  intro b c
  let t := fun k => selfModeProduct (EuclideanSpace.single k 1) b c
  have h (k) :
      ⟪selfModeContract b, c k⟫ = (((i : ℝ) + 1) * (i + 2) / 2) * t k ∧
        ⟪selfModeContract c, b k⟫ = (((i : ℝ) + 3) * (i + 4) / 2) * t k := by
    have h₁ := (sphericalHarmonic 5 (i + 1)).smul_mem r⁻¹ hφ
    have h₂ := (sphericalHarmonic 5 i).smul_mem s⁻¹ hψ
    simpa only [b, c, t, selfModeContract, selfModeProduct, selfModeEmbed, map_smul]
      using self_mode_coefficients i h₁ h₂ k
  rw [self_mode_product_sum]
  exact ⟨directional b c _ t (fun k => (h k).1) a, directional c b _ t (fun k => (h k).2) a⟩

end HarmonicMap
