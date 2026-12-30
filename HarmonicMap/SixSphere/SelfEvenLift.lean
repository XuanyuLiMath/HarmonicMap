module

public import HarmonicMap.SixSphere.SelfEvenRadius
public import Mathlib.MeasureTheory.Function.L2Space
import HarmonicMap.Analysis.L2Parseval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The weighted even projection as ordinary L² data

III.2D.2, `main.tex` lines 11619–11653. Multiplication by the radius
identifies the two weighted basis functions with r and its reciprocal.
The height law gives zero mass to both poles.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- Inner products of the radius, reciprocal radius, unit constant and lifted field. -/
theorem self_even_lift (a : 𝔼) (ha : ‖a‖ = 1) (f : ℝ → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let M := 75 * Real.pi / 256
    ∀ x y z u : Lp ℝ 2 ν, ⇑x =ᵐ[ν] r → ⇑y =ᵐ[ν] (fun t => (r t)⁻¹) →
      ⇑z =ᵐ[ν] (fun t => r t * f t) → ⇑u =ᵐ[ν] (fun _ => 1) →
        ⟪x, x⟫ = 6 / 7 ∧ ⟪y, y⟫ = 5 / 4 ∧ ⟪x, y⟫ = 1 ∧
        ⟪x, z⟫ = (∫ t, s t * f t ∂ν) ∧ ⟪y, z⟫ = (∫ t, f t ∂ν) ∧
        ⟪u, u⟫ = 1 ∧ ⟪u, x⟫ = M ∧ ⟪u, y⟫ = 6 / 5 * M ∧
        ⟪u, z⟫ = (∫ t, r t * f t ∂ν) ∧ ⟪z, z⟫ = ∫ t, s t * f t ^ 2 ∂ν := by
  intro ν s r M x y z u hx hy hz hu
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  obtain ⟨_, _, hm, hn, h₁, h₂, he⟩ := self_even_radius a ha
  have hp : ∀ᵐ t ∂ν, r t ^ 2 = s t ∧ r t * (r t)⁻¹ = 1 := he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [inner_eq_integral_of_aeeq x x hx hx, ← sq] using h₁
  · simpa only [inner_eq_integral_of_aeeq y y hy hy, ← sq] using h₂
  · rw [inner_eq_integral_of_aeeq x y hx hy]
    refine Eq.trans (integral_congr_ae (g := fun _ => (1 : ℝ)) (hp.mono fun _ ht => ht.2)) ?_
    simp
  · rw [inner_eq_integral_of_aeeq x z hx hz]
    refine integral_congr_ae ?_
    filter_upwards [hp] with t ht
    rw [← mul_assoc, ← sq, ht.1]
  · rw [inner_eq_integral_of_aeeq y z hy hz]
    refine integral_congr_ae ?_
    filter_upwards [hp] with t ht
    rw [← mul_assoc, mul_comm (r t)⁻¹, ht.2, one_mul]
  · rw [inner_eq_integral_of_aeeq u u hu hu]
    simp
  · simpa only [inner_eq_integral_of_aeeq u x hu hx, one_mul] using hm
  · simpa only [inner_eq_integral_of_aeeq u y hu hy, one_mul] using hn
  · simp only [inner_eq_integral_of_aeeq u z hu hz, one_mul]
  · rw [inner_eq_integral_of_aeeq z z hz hz]
    refine integral_congr_ae ?_
    filter_upwards [hp] with t ht
    rw [← sq, mul_pow, ht.1]

/-- Translate a two-vector projection and its residual back to the original field.
The mean and the second moment of the residual vanish. -/
theorem self_even_unlift (a : 𝔼) (ha : ‖a‖ = 1) (f : ℝ → ℝ) (m b : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) * b
    ∀ x y z : Lp ℝ 2 ν, ⇑x =ᵐ[ν] r → ⇑y =ᵐ[ν] (fun t => (r t)⁻¹) →
      ⇑z =ᵐ[ν] (fun t => r t * f t) →
      let p := (m - 5 / 4 * b) • x + b • y
      ⟪x, z - p⟫ = 0 → ⟪y, z - p⟫ = 0 →
        MemLp (fun t => r t * (f t - P t)) 2 ν ∧
        (∫ t, f t - P t ∂ν) = 0 ∧ (∫ t, (t ^ 2 - 1 / 7) * (f t - P t) ∂ν) = 0 ∧
        (∫ t, s t * P t ^ 2 ∂ν) = ⟪p, p⟫ ∧
        (∫ t, s t * (f t - P t) ^ 2 ∂ν) = ⟪z - p, z - p⟫ := by
  intro ν s r P x y z hx hy hz p h₁ h₂
  have he : ∀ᵐ t ∂ν, r t ^ 2 = s t ∧ r t * (r t)⁻¹ = 1 :=
    (self_even_radius a ha).2.2.2.2.2.2
  have hp : ⇑p =ᵐ[ν] fun t => r t * P t := by
    filter_upwards [Lp.coeFn_add ((m - 5 / 4 * b) • x) (b • y),
      Lp.coeFn_smul (m - 5 / 4 * b) x, Lp.coeFn_smul b y, hx, hy, he]
        with t h₃ h₄ h₅ h₆ h₇ ht
    unfold p P
    rw [h₃, Pi.add_apply, h₄, h₅, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, h₆, h₇, ← ht.1, ← inv_pow]
    have h : r t * ((r t)⁻¹ ^ 2) = (r t)⁻¹ := by
      rw [sq, ← mul_assoc, ht.2, one_mul]
    linear_combination -b * h
  have hv : ⇑(z - p) =ᵐ[ν] fun t => r t * (f t - P t) := by
    filter_upwards [Lp.coeFn_sub z p, hz, hp] with t ht h₃ h₄
    rw [ht, Pi.sub_apply, h₃, h₄, mul_sub]
  have norm (v : Lp ℝ 2 ν) (g : ℝ → ℝ) (h : ⇑v =ᵐ[ν] fun t => r t * g t) :
      (∫ t, s t * g t ^ 2 ∂ν) = ⟪v, v⟫ := by
    rw [inner_eq_integral_of_aeeq v v h h]
    refine integral_congr_ae ?_
    filter_upwards [he] with t ht
    rw [← sq, mul_pow, ht.1]
  refine ⟨(Lp.memLp (z - p)).ae_eq hv, ?_, ?_, norm p P hp, norm (z - p) _ hv⟩
  · refine Eq.trans ?_ h₂
    rw [inner_eq_integral_of_aeeq y _ hy hv]
    refine integral_congr_ae ?_
    filter_upwards [he] with t ht
    rw [← mul_assoc, mul_comm (r t)⁻¹, ht.2, one_mul]
  · let v := (6 / 7 : ℝ) • y - x
    have hv₀ : ⟪v, z - p⟫ = 0 := by
      unfold v
      rw [inner_sub_left, real_inner_smul_left, h₁, h₂, mul_zero, sub_zero]
    have hq : ⇑v =ᵐ[ν] fun t => 6 / 7 * (r t)⁻¹ - r t := by
      filter_upwards [Lp.coeFn_sub ((6 / 7 : ℝ) • y) x, Lp.coeFn_smul (6 / 7 : ℝ) y, hx, hy]
        with t h₃ h₄ h₅ h₆
      unfold v
      rw [h₃, Pi.sub_apply, h₄, Pi.smul_apply, smul_eq_mul, h₅, h₆]
    refine Eq.trans ?_ hv₀
    rw [inner_eq_integral_of_aeeq _ _ hq hv]
    refine integral_congr_ae ?_
    filter_upwards [he] with t ht
    have hr : r t ^ 2 = 1 - t ^ 2 := ht.1
    have h : (6 / 7 * (r t)⁻¹ - r t) * r t = t ^ 2 - 1 / 7 := by
      rw [sub_mul, mul_assoc, mul_comm (r t)⁻¹, ht.2, ← sq, hr]
      ring
    rw [← mul_assoc _ (r t), h]

end HarmonicMap
