module

public import HarmonicMap.SixSphere.SelfSCIntegral
import HarmonicMap.SixSphere.SelfEvenMoments
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Variance of the odd multiplier

III.5D.3 of `main.tex`. The probability weight of the radial projection
is four times the squared height divided by the squared radius. Its
first two multiplier moments use the reciprocal radius and a polynomial.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Exact first and second moments in the projection measure of (OC2). -/
theorem self_oc_moments (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let w := fun t => 4 * t ^ 2 / s t
    let T := fun t => Real.sqrt 5 / 12 * r t * (60.3075 - 6.477 * s t - 0.2805 * s t ^ 2)
    Integrable w ν ∧ (∫ t, w t ∂ν) = 1 ∧
      Integrable (fun t => w t * T t) ν ∧
      (∫ t, w t * T t ∂ν) = 1796373 / 1638400 * Real.sqrt 5 * Real.pi ∧
      Integrable (fun t => w t * T t ^ 2) ν ∧
      (∫ t, w t * T t ^ 2 ∂ν) = 198388294543 / 3203200000 := by
  intro ν s r w T
  have hw : Integrable w ν ∧ (∫ t, w t ∂ν) = 1 := by
    obtain ⟨hi, -, he⟩ := self_even_moments a ha 1
    simp only [pow_one] at hi he
    unfold w s
    simp_rw [mul_div_assoc]
    refine ⟨hi.const_mul 4, ?_⟩
    rw [integral_const_mul, he]
    norm_num
  let P := fun (k : ℕ) (x : ℝ) =>
    4 * (1 - x ^ 2) * (Real.sqrt 5 / 12 * x * (60.3075 - 6.477 * x ^ 2 - 0.2805 * x ^ 4)) ^ k
  have eq (k : ℕ) : (fun t => w t * T t ^ k) =ᵐ[ν] fun t => P k (r t) / s t := by
    filter_upwards [(self_even_radius a ha).2.2.2.2.2.2] with t ht
    have he : r t ^ 2 = s t := ht.1
    have he' : r t ^ 4 = s t ^ 2 := by rw [← he]; ring
    dsimp only [P, w, T]
    rw [he', he, show 1 - s t = t ^ 2 by unfold s; ring, div_mul_eq_mul_div]
  have h₁ := eq 1
  simp only [pow_one] at h₁
  have h₂ := eq 2
  let c : ℕ → ℝ
    | 1 => -267.138 * (Real.sqrt 5 / 12)
    | 3 => 24.786 * (Real.sqrt 5 / 12)
    | 5 => 1.122 * (Real.sqrt 5 / 12)
    | _ => 0
  have first := self_sc_integral a ha (P 1) 0 (241.23 * (Real.sqrt 5 / 12)) 6 c
    (fun M => 44.909325 * (Real.sqrt 5 / 12) * M)
    (by intro x; norm_num [sum_range_succ, c, P]; ring)
    (by intro M; norm_num [sum_range_succ, c, selfWRMoment]; ring)
  let d : ℕ → ℝ
    | 0 => 14547.978225 * (5 / 144)
    | 2 => -17672.871645 * (5 / 144)
    | 4 => 3157.369506 * (5 / 144)
    | 6 => -17.941698 * (5 / 144)
    | 8 => -14.219667 * (5 / 144)
    | 10 => -0.314721 * (5 / 144)
    | _ => 0
  have second := self_sc_integral a ha (P 2) 0 0 11 d
    (fun _ => 198388294543 / 3203200000)
    (by
      intro x
      unfold P
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num [sum_range_succ, d]
      ring)
    (by intro M; norm_num [sum_range_succ, d, selfWRMoment])
  refine ⟨hw.1, hw.2, first.1.congr h₁.symm, ?_, second.1.congr h₂.symm,
    (integral_congr_ae h₂).trans second.2⟩
  exact (integral_congr_ae h₁).trans (first.2.trans (by ring))

/-- The centered cost on the projection onto height divided by radius. -/
theorem self_oc_variance (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let w := fun t => 4 * t ^ 2 / s t
    let T := fun t => Real.sqrt 5 / 12 * r t * (60.3075 - 6.477 * s t - 0.2805 * s t ^ 2)
    let m := ∫ t, w t * T t ∂ν
    Integrable (fun t => w t * (T t - m) ^ 2) ν ∧
      (∫ t, w t * (T t - m) ^ 2 ∂ν) ≤ 2.86 := by
  intro ν s r w T m
  obtain ⟨iw, hw, i₁, h₁, i₂, h₂⟩ := self_oc_moments a ha
  have hm : m = 1796373 / 1638400 * Real.sqrt 5 * Real.pi := h₁
  have hl : 59.3 ≤ m ^ 2 := by
    rw [hm, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hpi : (3.141592 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 2
    linarith only [hpi]
  have he (t : ℝ) : w t * (T t - m) ^ 2 =
      w t * T t ^ 2 - 2 * m * (w t * T t) + m ^ 2 * w t := by ring
  have hi : Integrable (fun t => w t * T t ^ 2 - 2 * m * (w t * T t)) ν :=
    i₂.sub (i₁.const_mul _)
  simp_rw [he]
  refine ⟨hi.add (iw.const_mul _), ?_⟩
  rw [integral_add hi (iw.const_mul _), integral_sub i₂ (i₁.const_mul _),
    integral_const_mul, integral_const_mul]
  change (∫ t, w t * T t ^ 2 ∂ν) - 2 * m * m + m ^ 2 * (∫ t, w t ∂ν) ≤ 2.86
  change (∫ t, w t ∂ν) = 1 at hw
  change (∫ t, w t * T t ^ 2 ∂ν) = 198388294543 / 3203200000 at h₂
  rw [hw, h₂]
  linarith only [hl]

end HarmonicMap
