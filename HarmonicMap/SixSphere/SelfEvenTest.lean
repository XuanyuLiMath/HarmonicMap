module

public import HarmonicMap.Defs.SelfEven
import HarmonicMap.Sphere.QuadraticClasses
import HarmonicMap.Sphere.QuadraticPart
import HarmonicMap.Analysis.L2Parseval

/-!
# Coordinate tests for the normalized quadratic matrix

III.3C.2, `main.tex` lines 12469–12533. Test against the centered
product of two frame coordinates. Its matrix is the trace-free part
of the corresponding symmetric elementary matrix.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼
local notation "𝕊" => sphere (0 : 𝔼) 1

private theorem even_test_entry (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (i j k l : Fin 7) {p : 𝓛}
    (hp : ⇑p =ᵐ[μ] fun ξ => Real.sqrt (63 / 2) *
      (⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ - if i = j then 1 / 7 else 0)) :
    selfEvenEntry e p k l =
      ((if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0)) / 2 -
        if k = l ∧ i = j then 1 / 7 else 0 := by
  let R := Real.sqrt (63 / 2)
  let q := fun i j (ξ : 𝕊) => ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫
  let d : ℝ := if i = j then 1 / 7 else 0
  have hq (i j) : Continuous (q i j) :=
    (continuous_subtype_val.inner continuous_const).mul
      (continuous_subtype_val.inner continuous_const)
  have he : selfEvenEntry e p k l =
      R * (R * ((∫ ξ, q k l ξ * q i j ξ ∂μ) - (∫ ξ, q k l ξ ∂μ) * d)) := by
    rw [← integral_mul_const, ← integral_sub
      (integrable_sphere_of_continuous 6 (fun ξ => q k l ξ * q i j ξ) ((hq k l).mul (hq i j)))
      ((integrable_sphere_of_continuous 6 _ (hq k l)).mul_const d), ← integral_const_mul]
    refine congrArg (R * ·) (integral_congr_ae ?_)
    filter_upwards [hp] with ξ h
    change q k l ξ * p ξ = R * (q k l ξ * q i j ξ - q k l ξ * d)
    rw [show p ξ = R * (q i j ξ - d) from h, ← mul_sub, mul_left_comm]
  have h₁ := sphere_inner_moment 6 (e k) (e l)
  have h₂ := sphere_fourth_moment (d := 6) (e k) (e l) (e i) (e j)
  rw [he, ← mul_assoc, ← sq, show R ^ 2 = 63 / 2 from Real.sq_sqrt (by norm_num)]
  unfold d q
  simp only [e.inner_eq_ite, Nat.cast_ofNat] at h₁ h₂
  rw [h₁]
  rw [show (if k = i ∧ l = j then (1 : ℝ) else 0) =
    (if k = i then 1 else 0) * (if l = j then 1 else 0) by
      by_cases h : k = i <;> simp [h],
    show (if k = j ∧ l = i then (1 : ℝ) else 0) =
    (if k = j then 1 else 0) * (if l = i then 1 else 0) by
      by_cases h : k = j <;> simp [h],
    show (if k = l ∧ i = j then (1 : ℝ) / 7 else 0) =
    (if k = l then 1 else 0) * (if i = j then 1 / 7 else 0) by
      by_cases h : k = l <;> simp [h]]
  rw [show (if i = j then (1 : ℝ) / 7 else 0) = (if i = j then 1 else 0) / 7 by
    split <;> simp]
  linarith only [h₂]

/-- The Riesz representative of each entry, including diagonal entries. -/
theorem self_even_test (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i j : Fin 7) :
    ∃ p ∈ sphericalHarmonic 6 2,
      (∀ φ ∈ sphericalHarmonic 6 2, ⟪p, φ⟫ = selfEvenEntry e φ i j) ∧
      ∀ k l : Fin 7, selfEvenEntry e p k l =
        ((if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0)) / 2 -
          if k = l ∧ i = j then 1 / 7 else 0 := by
  obtain ⟨β, hβ, he, -⟩ := exists_quadratic_classes e
  let R := Real.sqrt (63 / 2)
  let d : ℝ := if i = j then 1 / 7 else 0
  let p := R • β i j
  have hp : ⇑p =ᵐ[μ] fun ξ => R * (⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ - d) := by
    filter_upwards [Lp.coeFn_smul R (β i j), he i j] with ξ h₁ h₂
    unfold p
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
  refine ⟨p, (sphericalHarmonic 6 2).smul_mem _ (hβ i j), ?_,
    fun k l => even_test_entry e i j k l hp⟩
  intro φ hφ
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  have hz : ⟪one, φ⟫ = 0 :=
    sphericalHarmonic_orthogonalFamily 6 (by decide : 0 ≠ 2) ⟨_, h₀⟩ ⟨_, hφ⟩
  have hq : ⇑(β i j + d • one) =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ := by
    filter_upwards [Lp.coeFn_add (β i j) (d • one), Lp.coeFn_smul d one, he i j, hone]
      with ξ h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄, mul_one, sub_add_cancel]
  unfold selfEvenEntry p
  rw [← inner_eq_integral_of_aeeq _ φ hq Filter.EventuallyEq.rfl, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hz, mul_zero, add_zero]

end HarmonicMap
