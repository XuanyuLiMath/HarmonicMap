module

public import HarmonicMap.SixSphere.SelfXOCoefficients
public import HarmonicMap.SixSphere.SelfXOProjectionNorm
import HarmonicMap.SixSphere.SelfXOBoundedPair
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairings with the cubic and quartic projections

III.4D.2, `main.tex` lines 14941–14955. The vanishing moments of
the odd and even remainders remove the low terms of the two
products. Apply the exact monic projection norms to what remains.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem xo_projection_linear (a : 𝔼) (ha : ‖a‖ = 1) (h K b v : ℝ)
    {e η : ℝ → ℝ} (he : ContinuousOn e (Icc (-1) 1)) (hη : ContinuousOn η (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let P := fun z : ℝ => (2.625 * z ^ 2 - 0.575) * b + v
    let L := fun z : ℝ => z ^ 3 - z / 3
    let M := fun z : ℝ => z ^ 4 - 6 / 11 * z ^ 2 + 1 / 33
    (∫ z, z * e z ∂ν) = 0 → (∫ z, η z ∂ν) = 0 → (∫ z, (z ^ 2 - 1 / 7) * η z ∂ν) = 0 →
      (∫ z, e z * z * P z ∂ν) = 21 / 8 * b * (∫ z, e z * L z ∂ν) ∧
      (∫ z, η z * w z * P z ∂ν) = 21 / 8 * K * b * (∫ z, η z * M z ∂ν) := by
  intro ν w P L M h₁ h₀ h₂
  have ie : Integrable (fun z => z * e z) ν := self_pair_integrable a ha (continuousOn_id.mul he)
  have iη : Integrable η ν := self_pair_integrable a ha hη
  have iq : Integrable (fun z => (z ^ 2 - 1 / 7) * η z) ν :=
    self_pair_integrable a ha (((continuousOn_id.pow 2).sub continuousOn_const).mul hη)
  have iL : Integrable (fun z => e z * L z) ν := self_pair_integrable a ha
    (he.mul (by unfold L; fun_prop))
  have iM : Integrable (fun z => η z * M z) ν := self_pair_integrable a ha
    (hη.mul (by unfold M; fun_prop))
  constructor
  · calc
      _ = ∫ z, 21 / 8 * b * (e z * L z) + (v + 0.3 * b) * (z * e z) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only [L, P]
        ring
      _ = _ := by
        rw [integral_add (iL.const_mul _) (ie.const_mul _), integral_const_mul,
          integral_const_mul, h₁, mul_zero, add_zero]
  · let c := 21 / 8 * K * b
    let d := K * (v - 0.575 * b) + (h - K / 7) * (21 / 8 * b) + 6 / 11 * c
    let m := (h - K / 7) * (v - 0.575 * b) - c / 33 + d / 7
    have il : Integrable (fun z => d * ((z ^ 2 - 1 / 7) * η z) + m * η z) ν :=
      (iq.const_mul d).add (iη.const_mul m)
    calc
      _ = ∫ z, c * (η z * M z) + (d * ((z ^ 2 - 1 / 7) * η z) + m * η z) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only [M, P, w, m, d, c]
        ring
      _ = _ := by
        rw [integral_add (iM.const_mul _) il, integral_add (iq.const_mul _) (iη.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, h₂, h₀, mul_zero,
          mul_zero, add_zero, add_zero]

private theorem xo_pair_scale {c I X Y Z : ℝ} (hi : |I| ≤ Real.sqrt X * Real.sqrt Y)
    (hc : |c| * Real.sqrt Y ≤ Z) : |c * I| ≤ Real.sqrt X * Z := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg c)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg X))

/-- Projection bounds for the odd and even scalar remainders in the mean comparison. -/
theorem self_xo_projection_pair (a : 𝔼) (ha : ‖a‖ = 1) (β Y b v : ℝ)
    {e η : ℝ → ℝ} (he : ContinuousOn e (Icc (-1) 1)) (hη : ContinuousOn η (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let R := selfWRSixR β Y
    let K := 0.45 * β + 1.5 * (Y / 10)
    let h := 0.69 * β - 3.5 * (Y / 10)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let P := fun z : ℝ => (2.625 * z ^ 2 - 0.575) * b + v
    (∫ z, z * e z ∂ν) = 0 → (∫ z, η z ∂ν) = 0 → (∫ z, (z ^ 2 - 1 / 7) * η z ∂ν) = 0 →
      |∫ z, e z * z * P z ∂ν| ≤ Real.sqrt (∫ z, e z ^ 2 ∂ν) * 0.20 * |b| ∧
      |∫ z, η z * w z * P z ∂ν| ≤
        Real.sqrt (∫ z, η z ^ 2 ∂ν) * (0.369 * Real.sqrt R) * 0.102 * |b| := by
  intro ν R K h w P h₁ h₀ h₂
  let L := fun z : ℝ => z ^ 3 - z / 3
  let M := fun z : ℝ => z ^ 4 - 6 / 11 * z ^ 2 + 1 / 33
  have hL : (∫ z, L z ^ 2 ∂ν) = 4 / 693 := (self_xo_projection_norm a ha).1
  have hM : (∫ z, M z ^ 2 ∂ν) = 128 / 99099 := (self_xo_projection_norm a ha).2
  have hk : |K| ≤ 0.3975 * Real.sqrt R := (self_xo_coefficients β Y 0 le_rfl zero_le_one).1
  obtain ⟨hl, hm⟩ := xo_projection_linear a ha h K b v he hη h₁ h₀ h₂
  change (∫ z, e z * z * P z ∂ν) = 21 / 8 * b * (∫ z, e z * L z ∂ν) at hl
  change (∫ z, η z * w z * P z ∂ν) = 21 / 8 * K * b * (∫ z, η z * M z ∂ν) at hm
  constructor
  · have hs : 21 / 8 * Real.sqrt (4 / 693) ≤ 0.20 := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact self_xo_projection_constants.1
    have hc : |21 / 8 * b| * Real.sqrt (∫ z, L z ^ 2 ∂ν) ≤ 0.20 * |b| := by
      rw [hL, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 21 / 8), mul_right_comm]
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg b)
    rw [hl, mul_assoc _ 0.20]
    exact xo_pair_scale (self_xo_scalar_pair a ha he (w := L) (by unfold L; fun_prop)) hc
  · have hs : 21 / 8 * 0.3975 * Real.sqrt (128 / 99099) ≤ 0.369 * 0.102 := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact self_xo_projection_constants.2
    have hc : |21 / 8 * K * b| * Real.sqrt (∫ z, M z ^ 2 ∂ν) ≤
        (0.369 * 0.102) * Real.sqrt R * |b| := by
      rw [hM, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 21 / 8)]
      calc
        _ ≤ 21 / 8 * (0.3975 * Real.sqrt R) * |b| * Real.sqrt (128 / 99099) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk (by norm_num)) (abs_nonneg b)) (Real.sqrt_nonneg _)
        _ = (21 / 8 * 0.3975 * Real.sqrt (128 / 99099)) * Real.sqrt R * |b| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg R)) (abs_nonneg b)
    rw [hm]
    exact (xo_pair_scale (self_xo_scalar_pair a ha hη (w := M) (by unfold M; fun_prop))
      hc).trans_eq (by ring)

end HarmonicMap
