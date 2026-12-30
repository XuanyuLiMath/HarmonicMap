module

public import HarmonicMap.SixSphere.SelfZonalCoeff
public import HarmonicMap.SixSphere.SelfZonalMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low zonal coefficients of the first expansion

III.2D.3, `main.tex` lines 11708–11728. The first two even squared
coefficients account for the entire projected energy Q. Orthogonality
to signed height removes the first odd coefficient.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The constant and linear zonal coefficients. -/
theorem self_zonal_low (ν : Measure ℝ) (f : ℝ → ℝ) :
    selfZonalCoeff ν f 0 = (∫ t, f t ∂ν) ∧
    selfZonalCoeff ν f 1 = (selfZonalC 0)⁻¹ * (∫ t, t * f t ∂ν) := by
  constructor
  · simp [selfZonalCoeff, selfZonal]
  · unfold selfZonalCoeff
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [selfZonal, div_eq_mul_inv]
    ring

private theorem two (t : ℝ) :
    selfZonalC 0 * selfZonalC 1 * selfZonal 2 t = t ^ 2 - 1 / 7 := by
  have hm : selfZonalC 0 ^ 2 = 1 / 7 := by rw [self_zonal_c_sq]; norm_num
  have h₀ := self_zonal_step 0 t
  have h₁ := self_zonal_step 1 t
  norm_num only [selfZonalLower, Nat.reduceAdd, Nat.reduceSub, zero_mul, add_zero] at h₀ h₁
  have h : selfZonal 0 t = 1 := by rw [selfZonal]
  rw [h] at h₀ h₁
  rw [mul_assoc, eq_sub_of_add_eq h₁.symm]
  linarith only [congrArg (t * ·) h₀, hm]

private theorem low_ratio :
    selfZonalA 2 = 35 / 2 * selfZonalD 2 * (selfZonalC 0 * selfZonalC 1) := by
  have hA : 0 ≤ selfZonalA 2 := Real.sqrt_nonneg _
  have hD : 0 ≤ selfZonalD 2 := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ hA (mul_nonneg (mul_nonneg (by norm_num) hD)
    (mul_nonneg (self_zonal_c_pos _).le (self_zonal_c_pos _).le))).mp
  rw [self_zonal_a_sq, mul_pow, mul_pow, mul_pow, self_zonal_d_sq, self_zonal_c_sq,
    self_zonal_c_sq]
  norm_num

/-- In the first expansion the terms in degrees zero and two give Q.
The two identities are algebraic and require no parity assumption. -/
theorem self_zonal_projected (ν : Measure ℝ) (f : ℝ → ℝ) :
    let F := selfZonalCoeff ν f
    let h := selfZonalH F
    let m := ∫ t, f t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν)
    h 0 ^ 2 = 4 / 5 * m ^ 2 ∧
      h 0 ^ 2 + h 2 ^ 2 = 6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2 := by
  intro F h m b
  have h₀ : F 0 = m := (self_zonal_low ν f).1
  have h₂ : selfZonalC 0 * selfZonalC 1 * F 2 = b / 14 := by
    unfold b F selfZonalCoeff
    rw [mul_div_cancel_left₀ _ (by norm_num : (14 : ℝ) ≠ 0), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← mul_assoc, two]
  have hA : selfZonalA 0 ^ 2 = 4 / 5 := by rw [self_zonal_a_sq]; norm_num
  have hD : selfZonalD 2 ^ 2 = 2 / 35 := by rw [self_zonal_d_sq]; norm_num
  have hL : h 0 ^ 2 = 4 / 5 * m ^ 2 := by
    have hd : selfZonalD 0 = 0 := by norm_num [selfZonalD]
    unfold h selfZonalH
    rw [hd, zero_mul, sub_zero, h₀, mul_pow, hA]
  have hQ : h 2 = selfZonalD 2 * (5 / 4 * b - m) := by
    unfold h selfZonalH
    rw [low_ratio, show 2 - 2 = (0 : ℕ) from rfl, h₀,
      mul_assoc _ (selfZonalC 0 * selfZonalC 1), h₂]
    ring
  refine ⟨hL, ?_⟩
  rw [hL, hQ, mul_pow, hD]
  ring

/-- The degree-one difference is zero for a profile orthogonal to height. -/
theorem self_zonal_perp (ν : Measure ℝ) (f : ℝ → ℝ) (h : (∫ t, t * f t ∂ν) = 0) :
    selfZonalH (selfZonalCoeff ν f) 1 = 0 := by
  rw [selfZonalH, (self_zonal_low ν f).2, h]
  norm_num [selfZonalD]

end HarmonicMap
