module

public import HarmonicMap.SixSphere.SelfZonalMass
public import HarmonicMap.SixSphere.SelfZonalByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first derivative expansion in zonal coordinates

III.2D.3, `main.tex` lines 11662–11708. The coefficient of the shifted
derivative in degree j is a positive scalar times h in degree j+1.
This identity uses the height recurrence in dimension six throughout.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem upper (j : ℕ) :
    Real.sqrt (((j : ℝ) + 1) * (j + 4)) * selfZonalA (j + 1) =
      ((j : ℝ) + 4) * selfZonalC j := by
  have hA : 0 ≤ selfZonalA (j + 1) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hA)
    (mul_nonneg (by positivity) (self_zonal_c_pos _).le)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, self_zonal_a_sq, self_zonal_c_sq]
  push_cast
  field_simp
  ring

private theorem lower (j : ℕ) :
    Real.sqrt (((j : ℝ) + 1) * (j + 4)) * selfZonalD (j + 1) =
      ((j : ℝ) + 1) * selfZonalLower j := by
  cases j with
  | zero => norm_num [selfZonalD, selfZonalLower]
  | succ j =>
    rw [selfZonalLower]
    have hD : 0 ≤ selfZonalD (j + 1 + 1) := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hD)
      (mul_nonneg (by positivity) (self_zonal_c_pos _).le)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, self_zonal_d_sq, self_zonal_c_sq]
    push_cast
    field_simp
    ring

/-- The shifted derivative in degree j gives the two-step difference in degree j+1. -/
theorem self_zonal_factor (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := selfZonalCoeff ν f
    selfZonalCoeff ν (fun t => D t - 2 * t * f t) j =
      Real.sqrt (((j : ℝ) + 1) * (j + 4)) * selfZonalH F (j + 1) := by
  intro ν F
  have h : (fun t => D t - 2 * t * f t) = (fun t => 1 * D t + (-2) * (t * f t)) := by
    ext t
    ring
  unfold F ν
  rw [h, self_zonal_linear a ha hD (g := fun t => t * f t) (continuousOn_id.mul hf),
    self_zonal_by_parts a ha hf hD hd, self_zonal_mul a ha hf, selfZonalH,
    mul_sub (Real.sqrt _), ← mul_assoc (Real.sqrt _) (selfZonalA _), upper,
    ← mul_assoc (Real.sqrt _) (selfZonalD _), lower, show j + 1 - 2 = j - 1 by omega]
  ring

end HarmonicMap
