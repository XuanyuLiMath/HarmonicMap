module

public import HarmonicMap.SixSphere.SelfZonalBasic
public import HarmonicMap.SixSphere.SelfZonalLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Normalizations at degrees one and two

III.4A.4, `main.tex` lines 13879–13886 and 13907–13919.
The height recurrence identifies both low coefficients with the
original mean and centered quadratic moment.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The low coefficients in one real component. -/
theorem self_wh_moments (a : 𝔼) (f : 𝕊 → ℝ) (Z : ℕ → ℝ) :
    let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
    let F := fun j => ∫ ξ, selfZonal j (z ξ) * f ξ ∂μ
    let m := ∫ ξ, f ξ ∂μ
    let b := 14 * (∫ ξ, (z ξ ^ 2 - 1 / 7) * f ξ ∂μ)
    Z 1 = selfZonalC 1 * F 2 + selfZonalC 0 * F 0 →
      F 0 = m ∧ F 2 ^ 2 = 3 / 16 * b ^ 2 ∧ Z 1 ^ 2 = (m + b / 2) ^ 2 / 7 := by
  intro z F m b hz
  have h₀ : F 0 = m := by simp [F, m, selfZonal]
  have h : selfZonalC 0 ^ 2 = 1 / 7 := by rw [self_zonal_c_sq]; norm_num
  have h' : selfZonalC 1 ^ 2 = 4 / 21 := by rw [self_zonal_c_sq]; norm_num
  have hq (t : ℝ) : selfZonalC 0 * selfZonalC 1 * selfZonal 2 t = t ^ 2 - 1 / 7 := by
    have hc := self_zonal_step 0 t
    have hl := self_zonal_step 1 t
    norm_num only [selfZonalLower, Nat.reduceAdd, Nat.reduceSub, zero_mul, add_zero] at hc hl
    have he : selfZonal 0 t = 1 := by rw [selfZonal]
    rw [he] at hc hl
    rw [mul_assoc, eq_sub_of_add_eq hl.symm]
    linarith only [congrArg (t * ·) hc, h]
  have hb : selfZonalC 0 * selfZonalC 1 * F 2 = b / 14 := by
    unfold F b
    rw [mul_div_cancel_left₀ _ (by norm_num : (14 : ℝ) ≠ 0), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← mul_assoc, hq]
  refine ⟨h₀, ?_, ?_⟩
  · have hs := congrArg (· ^ 2) hb
    simp only [mul_pow, h, h', div_pow] at hs
    linarith only [hs]
  · have hs : selfZonalC 0 * Z 1 = (m + b / 2) / 7 := by
      rw [hz, h₀, mul_add, ← mul_assoc, hb, ← mul_assoc, ← sq, h]
      ring
    have he := congrArg (· ^ 2) hs
    simp only [mul_pow, h, div_pow] at he
    linarith only [he]

end HarmonicMap
