module

public import HarmonicMap.SixSphere.SelfWRWeight
public import HarmonicMap.SixSphere.SelfGPMoments
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The three linear terms of the weak radial remainder

III.4A.5, `main.tex` lines 13986–13996. Allocate 2.9, .95 and .15
of the four units on the odd remainder to the three squares.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gp_square (a : 𝔼) (ha : ‖a‖ = 1) {g W : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (hw : ContinuousOn W (Icc (-1) 1)) (K A : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (-(2 * K * A)) * (∫ t, t * W t * g t ∂ν) ≤
      K ^ 2 * (∫ t, g t ^ 2 ∂ν) + A ^ 2 * (∫ t, t ^ 2 * W t ^ 2 ∂ν) := by
  intro ν
  have h₁ : Integrable (fun t => -(2 * K * A) * (t * W t * g t)) ν :=
    self_pair_integrable a ha (by fun_prop)
  have h₂ : Integrable (fun t => K ^ 2 * g t ^ 2) ν := self_pair_integrable a ha (by fun_prop)
  have h₃ : Integrable (fun t => A ^ 2 * (t ^ 2 * W t ^ 2)) ν :=
    self_pair_integrable a ha (by fun_prop)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add h₂ h₃]
  refine integral_mono h₁ (h₂.add h₃) fun t => ?_
  dsimp only
  linarith only [sq_nonneg (K * g t + A * t * W t)]

private theorem gp_three {α h A B C G Q R : ℝ}
    (hl : α ^ 2 ≤ 0.10) (hh : 0 ≤ h) (hh' : h ≤ 0.021)
    (hQ : Q ≤ 0.37) (hR : R ≤ 2.2)
    (hA : -(2 * 2.9 * α) * A ≤ 2.9 ^ 2 * G + α ^ 2 * Q)
    (hB : -(2 * 0.95 * (α * (-26.25 * α ^ 2))) * B ≤
      0.95 ^ 2 * G + (α * (-26.25 * α ^ 2)) ^ 2 * (4 / 693))
    (hC : -(2 * 0.15 * (α * h)) * C ≤ 0.15 ^ 2 * G + (α * h) ^ 2 * R) :
    -4 * G - 0.177 * α ^ 2 ≤ 2 * α * (A - 26.25 * α ^ 2 * B + h * C) := by
  have h₁ := mul_le_mul_of_nonneg_left hQ (sq_nonneg α)
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg α) hl 2) (sq_nonneg α)
  have h₃ := mul_le_mul_of_nonneg_left hR (sq_nonneg (α * h))
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hh' 2) (sq_nonneg α)
  linarith only [h₁, h₂, h₃, h₄, hA, hB, hC, sq_nonneg α]

/-- The signed linear terms cost four times the residual mass and .177 times l. -/
theorem self_gp_mixed (a : 𝔼) (ha : ‖a‖ = 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) {α h : ℝ}
    (hl : α ^ 2 ≤ 0.10) (hh : 0 ≤ h) (hh' : h ≤ 0.021) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (-4) * (∫ t, g t ^ 2 ∂ν) - 0.177 * α ^ 2 ≤
      2 * α * ((∫ t, t * (selfWRW (r t) + 54) * g t ∂ν) -
        26.25 * α ^ 2 * (∫ t, t * (t ^ 2 - 1 / 3) * g t ∂ν) +
        h * (∫ t, t * (r t * selfWRU (t ^ 2) - 22.5) * g t ∂ν)) := by
  intro ν r
  have hA := gp_square a ha hg (W := fun t => selfWRW (r t) + 54)
    (by unfold selfWRW selfWRU r; fun_prop) 2.9 α
  have hB := gp_square a ha hg (W := fun t => t ^ 2 - 1 / 3)
    (by fun_prop) 0.95 (α * (-26.25 * α ^ 2))
  have hC := gp_square a ha hg (W := fun t => r t * selfWRU (t ^ 2) - 22.5)
    (by unfold selfWRU r; fun_prop) 0.15 (α * h)
  obtain ⟨h₁, h₂⟩ := self_gp_moments a ha
  dsimp only at hB
  rw [h₁] at hB
  exact gp_three hl hh hh' ((self_wr_weight a ha).le.trans (by norm_num)) h₂.le hA hB hC

end HarmonicMap
