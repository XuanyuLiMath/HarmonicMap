module

public import HarmonicMap.SixSphere.SelfAngularPowers
import HarmonicMap.SixSphere.SelfRadialReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial integrals for the cylindrical trial fields

`main.tex` lines 10660–10715 and 10773–10786. The moment recurrence
determines the singular powers as well as the positive powers. Writing
the squared height as one minus the squared radius reduces both trial
polynomials to the even moments through degree six.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Radial moments needed for the trial form, with real exponents throughout. -/
theorem self_trial_radial (a : 𝔼) (ha : ‖a‖ = 1) :
    let M := fun i : ℝ => ∫ ξ : 𝕊, Real.sqrt (1 - ⟪(ξ : 𝔼), a⟫ ^ 2) ^ i ∂μ
    let R := 75 * Real.pi / 256
    M (-4) = 15 / 8 ∧ M (-3) = 8 / 5 * R ∧ M (-2) = 5 / 4 ∧ M (-1) = 6 / 5 * R ∧
      M 0 = 1 ∧ M 1 = R ∧ M 2 = 6 / 7 ∧ M 3 = 7 / 8 * R ∧ M 4 = 16 / 21 ∧
      M 6 = 160 / 231 := by
  intro M R
  have step (j : ℝ) (hj : -6 < j) : M (j + 2) = (6 + j) / (7 + j) * M j :=
    (self_angular_powers a ha hj).2
  have h₀ : M 0 = 1 := by simp [M]
  have h₁ : M 1 = R := by simpa only [M, Real.rpow_one] using self_radial_reference a ha
  have hn₂ : M (-2) = 5 / 4 := by
    have h := step (-2) (by norm_num)
    norm_num at h
    linarith
  have hn₁ : M (-1) = 6 / 5 * R := by
    have h := step (-1) (by norm_num)
    norm_num at h
    linarith
  have h₂ : M 2 = 6 / 7 := by
    simpa only [zero_add, add_zero, h₀, mul_one] using step 0 (by norm_num)
  have h₄ : M 4 = 16 / 21 := by
    have h := step 2 (by norm_num)
    norm_num [h₂] at h
    exact h
  refine ⟨?_, ?_, hn₂, hn₁, h₀, h₁, h₂, ?_, h₄, ?_⟩
  · have h := step (-4) (by norm_num)
    norm_num at h
    linarith
  · have h := step (-3) (by norm_num)
    norm_num at h
    linarith
  · have h := step 1 (by norm_num)
    norm_num at h
    linarith
  · have h := step 4 (by norm_num)
    norm_num [h₄] at h
    exact h

private theorem trial_even_polynomial (r : 𝕊 → ℝ) (hr : Continuous r)
    (h₂ : (∫ ξ, r ξ ^ 2 ∂μ) = 6 / 7) (h₄ : (∫ ξ, r ξ ^ 4 ∂μ) = 16 / 21)
    (h₆ : (∫ ξ, r ξ ^ 6 ∂μ) = 160 / 231)
    (f : 𝕊 → ℝ) (v A B C D : ℝ)
    (hf : ∀ ξ, f ξ = A + B * r ξ ^ 2 + C * r ξ ^ 4 + D * r ξ ^ 6)
    (hv : A + B * (6 / 7) + C * (16 / 21) + D * (160 / 231) = v) :
    Integrable f μ ∧ (∫ ξ, f ξ ∂μ) = v := by
  have hi (n : ℕ) (c : ℝ) : Integrable (fun ξ => c * r ξ ^ n) μ :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (hr.pow n))
  have h₀ : Integrable (fun _ : 𝕊 => A) μ := integrable_const _
  have h₁ : Integrable (fun ξ => A + B * r ξ ^ 2) μ := h₀.add (hi 2 B)
  have h₃ : Integrable (fun ξ => A + B * r ξ ^ 2 + C * r ξ ^ 4) μ := h₁.add (hi 4 C)
  rw [funext hf]
  refine ⟨h₃.add (hi 6 D), ?_⟩
  rw [integral_add h₃ (hi 6 D), integral_add h₁ (hi 4 C), integral_add h₀ (hi 2 B),
    integral_const_mul, integral_const_mul, integral_const_mul, h₂, h₄, h₆]
  simpa using hv

/-- The four radial integrals in the constant part of the cylindrical trial form. -/
theorem self_trial_radial_polynomial (a : 𝔼) (ha : ‖a‖ = 1) (b₀ : ℝ) :
    let x := fun ξ : 𝕊 => ⟪(ξ : 𝔼), a⟫ ^ 2
    let s := fun ξ => 1 - x ξ
    let r := fun ξ => Real.sqrt (s ξ)
    let k := fun ξ => 1 + b₀ * x ξ
    let J := fun ξ => s ξ * (5.25 * k ξ ^ 2 - 4 * b₀ * x ξ * k ξ + 4 * b₀ ^ 2 * x ξ * s ξ)
    let R := 75 * Real.pi / 256
    (∫ ξ, r ξ * x ξ ∂μ) = R / 8 ∧
      (∫ ξ, k ξ ^ 2 ∂μ) = 1 + 2 * b₀ / 7 + b₀ ^ 2 / 21 ∧
      (∫ ξ, 6 * J ξ - 14 * k ξ ^ 2 ∂μ) = 13 - 2 * b₀ / 7 + 25 * b₀ ^ 2 / 21 ∧
      (∫ ξ, J ξ - 4 * k ξ ^ 2 ∂μ) = 1 / 2 - 11 * b₀ / 21 + 5 * b₀ ^ 2 / 42 := by
  intro x s r k J R
  have hr : Continuous r := (continuous_const.sub
    ((continuous_subtype_val.inner continuous_const).pow 2)).sqrt
  have hs (ξ : 𝕊) : s ξ = r ξ ^ 2 := by
    refine (Real.sq_sqrt (show 0 ≤ s ξ from sub_nonneg.mpr ?_)).symm
    have h := abs_real_inner_le_norm (ξ : 𝔼) a
    rw [mem_sphere_zero_iff_norm.mp ξ.2, ha, one_mul] at h
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hx (ξ : 𝕊) : x ξ = 1 - r ξ ^ 2 := by rw [← hs]; exact (sub_sub_cancel _ _).symm
  obtain ⟨-, -, -, -, -, h₁, h₂, h₃, h₄, h₆⟩ := self_trial_radial a ha
  simp only [Real.rpow_one, Real.rpow_ofNat] at h₁ h₂ h₃ h₄ h₆
  have aux := trial_even_polynomial r hr h₂ h₄ h₆
  have hk := aux (fun ξ => k ξ ^ 2) (1 + 2 * b₀ / 7 + b₀ ^ 2 / 21)
    ((1 + b₀) ^ 2) (-2 * b₀ * (1 + b₀)) (b₀ ^ 2) 0
    (fun ξ => by unfold k; rw [hx]; ring) (by ring)
  have hJ := aux J (9 / 2 + 13 * b₀ / 21 + 13 * b₀ ^ 2 / 42)
    0 (21 / 4 + 13 * b₀ / 2 + 5 * b₀ ^ 2 / 4) (-13 * b₀ / 2 + 3 * b₀ ^ 2 / 2)
    (-11 * b₀ ^ 2 / 4) (fun ξ => by unfold J k; rw [hx, hs]; ring) (by ring)
  refine ⟨?_, hk.2, ?_, ?_⟩
  · have he (ξ : 𝕊) : r ξ * x ξ = r ξ - r ξ ^ 3 := by rw [hx]; ring
    simp_rw [he]
    have hi : Integrable (fun ξ => r ξ ^ 3) μ := integrable_sphere_of_continuous 6 _ (hr.pow 3)
    rw [integral_sub (integrable_sphere_of_continuous 6 _ hr) hi]
    have hm : (∫ ξ, r ξ ∂μ) = R := h₁
    have hn : (∫ ξ, r ξ ^ 3 ∂μ) = 7 / 8 * R := h₃
    rw [hm, hn]
    ring
  · rw [integral_sub (hJ.1.const_mul _) (hk.1.const_mul _), integral_const_mul,
      integral_const_mul, hJ.2, hk.2]
    ring
  · rw [integral_sub hJ.1 (hk.1.const_mul _), integral_const_mul, hJ.2, hk.2]
    ring

end HarmonicMap
