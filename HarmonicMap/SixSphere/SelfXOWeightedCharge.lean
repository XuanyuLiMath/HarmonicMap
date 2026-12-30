module

public import HarmonicMap.SixSphere.SelfXOQuartic
public import HarmonicMap.SixSphere.SelfXOCoefficients
public import HarmonicMap.SixSphere.SelfXOCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of the weighted residual in the low product

III.4D.3 of `main.tex`. The leading coefficient of the product
of the two weak factors is controlled by 0.202 times the weak
budget. Absorb the resulting functional using the independent
allowance for the weighted strong remainder.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem xo_weighted_charge {K β R J Δ D I : ℝ} (hd : 0 ≤ Δ)
    (hk : |K * β| ≤ 0.202 * R) (hD : D ≤ Δ * J ^ 2)
    (hi : I ^ 2 ≤ (21 / 8 * (K * β)) ^ 2 * (8 / 21 * (2 / 231)) * D) :
    62.5 * I ≤ 6 * Δ + 0.152 * R ^ 2 * J ^ 2 := by
  have hk' := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at hk'
  have h := hi.trans (mul_le_mul_of_nonneg_left hD (by positivity))
  have h₁ : 0 ≤ 6 * Δ + -(62.5 * I) + 0.152 * R ^ 2 * J ^ 2 := by
    refine self_xo_young (by positivity) (by positivity) ?_
    linarith only [h, mul_le_mul_of_nonneg_right hk' (mul_nonneg hd (sq_nonneg J)),
      show 0 ≤ R ^ 2 * Δ * J ^ 2 by positivity]
  linarith only [h₁]

/-- The signed cost before insertion of the exact low coefficients. -/
theorem self_xo_weighted_charge (a : 𝔼) (ha : ‖a‖ = 1) (β Y J : ℝ) {Δ : ℝ}
    (hd : 0 ≤ Δ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let m := ∫ t, f t ∂ν
    let b := 14 * ∫ t, (t ^ 2 - 1 / 7) * f t ∂ν
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) * b
    let R := selfWRSixR β Y
    let μy := Y / 10 - 0.2 * β
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let Fy := fun z : ℝ => μy + 21 / 8 * (z ^ 2 - 1 / 7) * β
    (∫ t, s t * (f t - P t) ^ 2 ∂ν) ≤ Δ * J ^ 2 →
    62.5 * (∫ t, w t * Fy t * (f t - P t) ∂ν) ≤ 6 * Δ + 0.152 * R ^ 2 * J ^ 2 := by
  intro ν s m b P R μy h K w Fy hD
  have hk : |K * β| ≤ 0.202 * R :=
    (self_xo_coefficients β Y 0 le_rfl (by norm_num)).2.2
  let A := (h - K / 7) * (μy - 3 / 8 * β)
  let B := (h - K / 7) * (21 / 8 * β) + K * (μy - 3 / 8 * β)
  let C := 21 / 8 * (K * β)
  have he (t : ℝ) : w t * Fy t = A + B * t ^ 2 + C * t ^ 4 := by
    unfold w Fy A B C
    ring
  refine xo_weighted_charge hd hk hD ?_
  simp_rw [he]
  exact self_xo_quartic a ha hf A B C

end HarmonicMap
