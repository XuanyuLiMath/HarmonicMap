module

public import HarmonicMap.Defs.SelfAW
public import HarmonicMap.SixSphere.SelfWRSixEval
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd radial source at angular degree two

III.4C.3, `main.tex` lines 14812–14834. The first moment of the
odd remainder vanishes. Only the cubic part of the source remains
in the pairing, so its cost uses the sixth height moment.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem aw_two_odd_integral (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let q := 1 - selfAWU (-1) 0 / 108
    let d : ℝ := 1.625 / 108
    (∫ z, z ^ 2 * (q - d * z ^ 2) ^ 2 + 100 * d ^ 2 * (z ^ 2) ^ 3 ∂ν) ≤ 0.08 := by
  intro ν q d
  calc
    _ = ∫ z, 0 * (z ^ 2) ^ 0 + q ^ 2 * (z ^ 2) ^ 1 + (-2 * q * d) * (z ^ 2) ^ 2 +
        (101 * d ^ 2) * (z ^ 2) ^ 3 + 0 * (z ^ 2) ^ 4 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      ring
    _ ≤ _ := by
      rw [self_wr_six_eval_4 a ha 0 (q ^ 2) (-2 * q * d) (101 * d ^ 2) 0]
      norm_num [q, d, selfAWU, selfWRU]

/-- The odd source after removing the common factor in the contraction of the constant mode. -/
theorem self_aw_two_odd (a : 𝔼) (ha : ‖a‖ = 1) (α : ℝ) {e : ℝ → ℝ}
    (he : ContinuousOn e (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, z * e z ∂ν) = 0 →
    (∫ z, (α * z * (1 - selfAWU (-1) (z ^ 2) / 108) + e z) ^ 2 ∂ν) ≤
      0.08 * α ^ 2 + 1.01 * (∫ z, e z ^ 2 ∂ν) := by
  intro ν hz
  let q := 1 - selfAWU (-1) 0 / 108
  let d : ℝ := 1.625 / 108
  let W := fun z : ℝ => z ^ 2 * (q - d * z ^ 2) ^ 2 + 100 * d ^ 2 * (z ^ 2) ^ 3
  have hw : (∫ z, W z ∂ν) ≤ 0.08 := aw_two_odd_integral a ha
  have hu (z : ℝ) : 1 - selfAWU (-1) (z ^ 2) / 108 = q - d * z ^ 2 := by
    dsimp only [q, d, selfAWU, selfWRU]
    ring
  have i₀ : Integrable (fun z => (α * z * (q - d * z ^ 2) + e z) ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have i₁ : Integrable (fun z => α ^ 2 * W z) ν :=
    self_pair_integrable a ha (by unfold W; fun_prop)
  have i₂ : Integrable (fun z => 2 * α * q * (z * e z)) ν :=
    self_pair_integrable a ha (by fun_prop)
  have i₃ : Integrable (fun z => 1.01 * e z ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  simp_rw [hu]
  calc
    _ ≤ ∫ z, α ^ 2 * W z + 2 * α * q * (z * e z) + 1.01 * e z ^ 2 ∂ν := by
      refine integral_mono i₀ ((i₁.add i₂).add i₃) fun z => ?_
      dsimp only [W]
      linarith only [sq_nonneg (10 * d * α * z ^ 3 + 0.1 * e z)]
    _ ≤ _ := by
      have hs := integral_add (i₁.add i₂) i₃
      simp only [Pi.add_apply] at hs
      rw [hs, integral_add i₁ i₂]
      simp only [integral_const_mul, hz, mul_zero, add_zero]
      linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg α)]

end HarmonicMap
