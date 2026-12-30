module

public import HarmonicMap.SixSphere.SelfZonalByParts
import HarmonicMap.SixSphere.SelfAngularAffine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthonormality of the zonal recurrence

III.2D.3, `main.tex` lines 11662–11776. Integration against the constant
profile first gives zero mean in every positive degree. Moving height
multiplication across the pairing then determines the entire Gram matrix.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- All modes except the constant have mean zero. -/
theorem self_zonal_mean (a : 𝔼) (ha : ‖a‖ = 1) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfZonalCoeff ν (fun _ => 1) (j + 1) = 0 := by
  intro ν
  let F := selfZonalCoeff ν (fun _ => 1)
  have h (i : ℕ) :
      0 = ((i : ℝ) + 6) * selfZonalC i * F (i + 1) +
        (1 - (i : ℝ)) * selfZonalLower i * F (i - 1) := by
    have he := self_zonal_by_parts a ha (f := fun _ => 1) (D := fun _ => 0)
      continuousOn_const continuousOn_const (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ)) i
    have hz : selfZonalCoeff ν (fun _ => 0) i = 0 := by simp [selfZonalCoeff]
    exact hz.symm.trans he
  change F (j + 1) = 0
  induction j using Nat.twoStepInduction with
  | zero =>
    have he := h 0
    rw [selfZonalLower, mul_zero, zero_mul, add_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (mul_ne_zero (by norm_num) (self_zonal_c_pos 0).ne')
  | one =>
    have he := h 1
    rw [Nat.cast_one, sub_self, zero_mul, zero_mul, add_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (mul_ne_zero (by norm_num) (self_zonal_c_pos 1).ne')
  | more i hi _ =>
    have he := h (i + 2)
    rw [show i + 2 - 1 = i + 1 from rfl, hi, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (mul_ne_zero (by positivity) (self_zonal_c_pos _).ne')

private theorem lower_delta (i k : ℕ) :
    selfZonalLower i * (if i - 1 = k then 1 else 0) =
      selfZonalC k * (if i = k + 1 then 1 else 0) := by
  cases i with
  | zero => simp [selfZonalLower]
  | succ i =>
    by_cases h : i = k
    · subst k
      simp [selfZonalLower]
    · simp [selfZonalLower, h]

private theorem flip_delta (i k : ℕ) :
    (if i = k then (1 : ℝ) else 0) = if k = i then 1 else 0 := by
  by_cases h : i = k
  · subst k
    rfl
  · simp [h, Ne.symm h]

private theorem commute (a : 𝔼) (ha : ‖a‖ = 1) (i k : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let G := fun j l => selfZonalCoeff ν (selfZonal j) l
    selfZonalC i * G (i + 1) k + selfZonalLower i * G (i - 1) k =
      selfZonalC k * G i (k + 1) + selfZonalLower k * G i (k - 1) := by
  intro ν G
  unfold G
  rw [self_zonal_symm ν (i + 1) k, self_zonal_symm ν (i - 1) k]
  unfold ν
  rw [← self_zonal_mul a ha (self_zonal_continuous k).continuousOn i,
    ← self_zonal_mul a ha (self_zonal_continuous i).continuousOn k]
  unfold selfZonalCoeff
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  ring

/-- The Gram matrix in the probability measure is the identity. -/
theorem self_zonal_ortho (a : 𝔼) (ha : ‖a‖ = 1) (i k : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfZonalCoeff ν (selfZonal i) k = if i = k then 1 else 0 := by
  intro ν
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  induction i using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      have he : selfZonal 0 = fun _ => 1 := by ext t; rw [selfZonal]
      rw [he]
      cases k with
      | zero => simp [selfZonalCoeff, he]
      | succ k =>
        simpa using self_zonal_mean a ha k
    | succ i =>
      have h := commute a ha i k
      change selfZonalC i * selfZonalCoeff ν (selfZonal (i + 1)) k +
        selfZonalLower i * selfZonalCoeff ν (selfZonal (i - 1)) k =
        selfZonalC k * selfZonalCoeff ν (selfZonal i) (k + 1) +
        selfZonalLower k * selfZonalCoeff ν (selfZonal i) (k - 1) at h
      rw [ih (i - 1) (Nat.lt_succ_of_le (Nat.sub_le _ _)) k,
        ih i (Nat.lt_succ_self i) (k + 1), ih i (Nat.lt_succ_self i) (k - 1),
        lower_delta i k, flip_delta i (k - 1), lower_delta k i,
        flip_delta k (i + 1)] at h
      apply mul_left_cancel₀ (self_zonal_c_pos i).ne'
      exact add_right_cancel (h.trans (add_comm _ _))

end HarmonicMap
