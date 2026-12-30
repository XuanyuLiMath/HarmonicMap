module

public import HarmonicMap.Defs.SelfFO
public import HarmonicMap.SixSphere.SelfWRBessel
public import HarmonicMap.SixSphere.SelfWRParity
public import HarmonicMap.SixSphere.SelfZonalER
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Round weights on the odd zonal coefficients

III.5D.4 of `main.tex`. The first odd coefficient and its two-step
difference vanish. The round Bessel bound controls the weighted series.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem shift {F : ℕ → ℝ} {S : ℝ} (hf : HasSum (fun j => F j ^ 2) S)
    (he : ∀ j, Even j → F j = 0) (h₁ : F 1 = 0) :
    HasSum (fun i => F (2 * i + 3) ^ 2) S := by
  have hi : Function.Injective (fun i : ℕ => 2 * i + 3) := by
    intro i j h
    change 2 * i + 3 = 2 * j + 3 at h
    omega
  refine (hi.hasSum_iff (f := fun j => F j ^ 2) ?_).mpr hf
  intro j hj
  by_cases h : j = 1
  · rw [h, h₁, zero_pow (by decide : 2 ≠ 0)]
  have hj' : Even j := by
    rw [Nat.even_iff]
    by_contra hn
    exact hj ⟨(j - 3) / 2, by change 2 * ((j - 3) / 2) + 3 = j; omega⟩
  rw [he j hj', zero_pow (by decide : 2 ≠ 0)]

/-- The lower bound includes the first odd degree and the upper bound
gives summability by the ordinary round energy. -/
theorem self_fo_weight (j : ℕ) (hj : 3 ≤ j) :
    13.5 ≤ selfFOWeight j ∧ selfFOWeight j ≤ 2.33 * selfWRLambda j := by
  by_cases h₃ : j = 3
  · norm_num [h₃, selfFOWeight, selfWRLambda]
  by_cases h₅ : j = 5
  · norm_num [h₅, selfFOWeight, selfWRLambda]
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  rw [selfFOWeight, ite_eq_right h₃, ite_eq_right h₅, selfWRLambda]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j : ℝ) + 9 by positivity)]
  · linarith

/-- The data needed to apply the odd rows to a continuous profile. -/
theorem self_fo_data (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let F := selfZonalCoeff ν f
    let H := selfZonalH F
    let S := ∫ t, f t ^ 2 ∂ν
    let W := fun i => selfFOWeight (2 * i + 3) * F (2 * i + 3) ^ 2
    (∫ t, t * f t ∂ν) = 0 →
    F 1 = 0 ∧ HasSum (fun i => F (2 * i + 3) ^ 2) S ∧
    HasSum (fun i => H (2 * i + 3) ^ 2) (∫ t, s t * f t ^ 2 ∂ν) ∧
    Summable W ∧ 13.5 * S ≤ ∑' i, W i := by
  intro ν s F H S W h₀
  have h₁ : F 1 = 0 := by unfold F; rw [(self_zonal_low ν f).2, h₀, mul_zero]
  have hs := shift (F := F) (self_zonal_parseval a ha hf)
    (fun j hj => (self_zonal_odd a ha he j hj).1) h₁
  refine ⟨h₁, hs, shift (F := H) (self_zonal_first a ha hf hD hd).1
    (fun j hj => (self_zonal_odd a ha he j hj).2) (self_zonal_perp ν f h₀), ?_⟩
  obtain ⟨L, hl, -⟩ := self_wr_bessel a ha hf hD hd
  have hi : Function.Injective (fun i : ℕ => 2 * i + 3) := by
    intro i j h
    change 2 * i + 3 = 2 * j + 3 at h
    omega
  have h (i : ℕ) := self_fo_weight (2 * i + 3) (by omega)
  have hw : Summable W := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg
      (le_trans (by norm_num) (h i).1) (sq_nonneg _)) ?_
      ((hl.summable.comp_injective hi).mul_left 2.33)
    intro i
    change W i ≤ 2.33 * (selfWRLambda (2 * i + 3) * F (2 * i + 3) ^ 2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i).2 (sq_nonneg _)
  exact ⟨hw, hasSum_le (fun i => mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _))
    (hs.mul_left 13.5) hw.hasSum⟩

end HarmonicMap
