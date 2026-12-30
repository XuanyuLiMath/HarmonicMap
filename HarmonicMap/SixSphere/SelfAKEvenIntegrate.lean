module

public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfAKAverage
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# The integrated lower bound after grouping

III.5A.3 of `main.tex`. Only two terms need to be combined before dropping the mean-zero
contribution. The reserve in the symmetric potential pays for the mixed integral.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integrate the pointwise bound, charging the trace and mean terms separately. -/
theorem self_ak_even_integrate (a : 𝔼) (ha : ‖a‖ = 1)
    (F B T U D Y W Z : ℝ → ℝ) {p X c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hX : 0 ≤ X) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable F ρ → Integrable B ρ → Integrable T ρ → Integrable U ρ →
    Integrable D ρ → Integrable Y ρ → Integrable W ρ → Integrable Z ρ →
    (10.378 - 4.89 * p - 0.630 * p ^ 2 ≤ ∫ z, U z ∂ρ) →
    (∫ z, D z ∂ρ) ≤ c →
    -(0.88 * X + 6.70 * (∫ z, Y z ∂ρ)) ≤ 2 * (∫ z, W z ∂ρ) →
    (∫ z, Z z ∂ρ) = 0 →
    (∀ z ∈ Icc (-1 : ℝ) 1,
      B z + T z + U z * X - D z + 6.70 * Y z + 2 * W z + Z z ≤ F z) →
    (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * X +
      ((∫ z, T z ∂ρ) - c) + (∫ z, B z ∂ρ) ≤ ∫ z, F z ∂ρ := by
  intro ρ iF iB iT iU iD iY iW iZ hu hd hw hz h
  have i₁ : Integrable (fun z => B z + T z) ρ := iB.add iT
  have i₂ : Integrable (fun z => B z + T z + U z * X) ρ := i₁.add (iU.mul_const X)
  have i₃ := i₂.sub' iD
  have i₄ : Integrable (fun z => B z + T z + U z * X - D z + 6.70 * Y z) ρ :=
    i₃.add (iY.const_mul _)
  have i₅ : Integrable (fun z => B z + T z + U z * X - D z + 6.70 * Y z + 2 * W z) ρ :=
    i₄.add (iW.const_mul _)
  have hm : (∫ z, B z + T z + U z * X - D z + 6.70 * Y z + 2 * W z + Z z ∂ρ) ≤
      ∫ z, F z ∂ρ := by
    apply integral_mono_ae (i₅.add iZ) iF
    filter_upwards [(self_angular_poles a ha).1] with z ht
    exact h z ⟨by nlinarith, by nlinarith⟩
  rw [integral_add i₅ iZ, integral_add i₄ (iW.const_mul _), integral_add i₃ (iY.const_mul _),
    integral_sub i₂ iD, integral_add i₁ (iU.mul_const X), integral_add iB iT,
    integral_const_mul, integral_const_mul, integral_mul_const, hz] at hm
  linarith only [hm, hw, hd, mul_le_mul_of_nonneg_right hu hX,
    mul_le_mul_of_nonneg_right (self_ak_average_final hp hp') hX]

end HarmonicMap
