module

public import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The low product of the weak coefficients

III.4D.1 and III.4D.3, `main.tex` lines 14905–14908 and 14990–15003.
The product is quadratic in squared height. Ordinary and reciprocal
moments give the coefficients of v and b in its pairing with P_b.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem xo_product_eval (a : 𝔼) (ha : ‖a‖ = 1) (c₀ c₁ c₂ : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun z : ℝ => c₀ * (z ^ 2) ^ 0 + c₁ * (z ^ 2) ^ 1 + c₂ * (z ^ 2) ^ 2
    let Q := fun z => P z / (1 - z ^ 2)
    Integrable P ν ∧ Integrable Q ν ∧
      (∫ z, P z ∂ν) = c₀ + c₁ / 7 + c₂ / 21 ∧
      (∫ z, Q z ∂ν) = c₀ * (5 / 4) + c₁ / 4 + c₂ * (3 / 28) := by
  intro ν P Q
  have hi (c : ℝ) (i : ℕ) : Integrable (fun z : ℝ => c * (z ^ 2) ^ i) ν :=
    self_pair_integrable a ha
      (continuous_const.mul ((continuous_id.pow 2).pow i)).continuousOn
  have hj (c : ℝ) (i : ℕ) : Integrable (fun z : ℝ => c * ((z ^ 2) ^ i / (1 - z ^ 2))) ν :=
    (self_even_moments a ha i).1.const_mul c
  have h₁ : Integrable (fun z => c₀ * (z ^ 2) ^ 0 + c₁ * (z ^ 2) ^ 1) ν :=
    (hi c₀ 0).add (hi c₁ 1)
  have h₂ : Integrable (fun z => c₀ * ((z ^ 2) ^ 0 / (1 - z ^ 2)) +
      c₁ * ((z ^ 2) ^ 1 / (1 - z ^ 2))) ν := (hj c₀ 0).add (hj c₁ 1)
  have he : Q = fun z => c₀ * ((z ^ 2) ^ 0 / (1 - z ^ 2)) +
      c₁ * ((z ^ 2) ^ 1 / (1 - z ^ 2)) + c₂ * ((z ^ 2) ^ 2 / (1 - z ^ 2)) := by
    funext z
    simp only [Q, P, add_div, mul_div_assoc]
  rw [he]
  refine ⟨h₁.add (hi c₂ 2), h₂.add (hj c₂ 2), ?_, ?_⟩
  · have hm (i : ℕ) : (∫ z, (z ^ 2) ^ i ∂ν) =
        15 / ((2 * (i : ℝ) + 1) * (2 * i + 3) * (2 * i + 5)) :=
      (self_even_moments a ha i).2.1
    unfold P
    rw [integral_add h₁ (hi c₂ 2), integral_add (hi c₀ 0) (hi c₁ 1)]
    simp only [integral_const_mul, hm]
    push_cast
    ring
  · have hm (i : ℕ) : (∫ z, (z ^ 2) ^ i / (1 - z ^ 2) ∂ν) =
        15 / (4 * (2 * (i : ℝ) + 1) * (2 * i + 3)) :=
      (self_even_moments a ha i).2.2
    rw [integral_add h₂ (hj c₂ 2), integral_add (hj c₀ 0) (hj c₁ 1)]
    simp only [integral_const_mul, hm]
    push_cast
    ring

/-- The two coefficients of the low product against the strong average. -/
theorem self_xo_product (a : 𝔼) (ha : ‖a‖ = 1) (β Y : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let μy := Y / 10 - 0.2 * β
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let Fy := fun z : ℝ => μy + 21 / 8 * (z ^ 2 - 1 / 7) * β
    let D := fun z : ℝ => (1 - z ^ 2)⁻¹ - 1.45
    let Uv := h * μy + K * β / 14
    let Ub := (21 / 8 * h * β + K * (μy + β)) / 14 - Uv / 5
    Integrable (fun z => w z * Fy z) ν ∧ Integrable (fun z => w z * Fy z * D z) ν ∧
      (∫ z, w z * Fy z ∂ν) = Uv ∧ (∫ z, w z * Fy z * D z ∂ν) = Ub := by
  intro ν μy h K w Fy D Uv Ub
  let c₀ := (h - K / 7) * (μy - 3 / 8 * β)
  let c₁ := (h - K / 7) * (21 / 8 * β) + K * (μy - 3 / 8 * β)
  let c₂ := 21 / 8 * K * β
  let P := fun z : ℝ => c₀ * (z ^ 2) ^ 0 + c₁ * (z ^ 2) ^ 1 + c₂ * (z ^ 2) ^ 2
  let Q := fun z => P z / (1 - z ^ 2)
  have he (z : ℝ) : w z * Fy z = P z := by
    unfold w Fy P c₀ c₁ c₂
    ring
  have hd (z : ℝ) : P z * D z = Q z - 1.45 * P z := by
    unfold D Q
    rw [mul_sub, div_eq_mul_inv, mul_comm (P z) 1.45]
  obtain ⟨iP, iQ, hP, hQ⟩ := xo_product_eval a ha c₀ c₁ c₂
  change Integrable P ν at iP
  change Integrable Q ν at iQ
  simp only [he, hd]
  refine ⟨iP, iQ.sub (iP.const_mul _), ?_, ?_⟩
  · refine hP.trans ?_
    unfold c₀ c₁ c₂ Uv
    ring
  · rw [integral_sub iQ (iP.const_mul _), integral_const_mul]
    change (∫ z, P z ∂ν) = _ at hP
    change (∫ z, Q z ∂ν) = _ at hQ
    rw [hP, hQ]
    unfold c₀ c₁ c₂ Ub Uv
    ring

end HarmonicMap
