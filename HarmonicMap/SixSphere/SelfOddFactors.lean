module

public import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial factors for the two cubic blocks

III.3B.1, `main.tex` lines 12161–12199. The two signed overlaps use the
profiles in the order and with the signs displayed in the paper. The
height law already includes the normalized measure of the six-sphere.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The four cubic diagonal factors and the degree-one coefficient in (3B.1). -/
theorem self_odd_factors :
    let m := fun k : ℕ => ((3 - (k : ℝ)) * (7 + k)) / (9 * 11) +
      ((4 - (k : ℝ)) * (8 + k)) / (11 * 13) - 1 / 7
    let β := 18 * (6 / 7 - m 1) / 4
    m 0 = 80 / 273 ∧ m 1 = 170 / 819 ∧ m 2 = 8 / 91 ∧ m 3 = -6 / 91 ∧
    m 0 < 0.2931 ∧ m 1 < 0.2076 ∧ m 2 < 0.088 ∧ m 3 < -0.0659 ∧
    β = 38 / 13 ∧ 2.92 < β ∧ β < 2.925 := by
  norm_num

private theorem odd_radial_poly (a : 𝔼) (ha : ‖a‖ = 1) (A B C D E : ℝ)
    {f : ℝ → ℝ} {w : ℝ}
    (he : ∀ z : ℝ, 0 < 1 - z ^ 2 → f z =
      A * (z ^ 2) ^ 0 + B * (z ^ 2) ^ 1 + C * (z ^ 2) ^ 2 +
        D * (z ^ 2) ^ 3 + E * (z ^ 2) ^ 4)
    (hw : A + B / 7 + C / 21 + D * (5 / 231) + E * (5 / 429) = w) :
    (∫ z, f z ∂(μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))) = w := by
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  have h (k : ℕ) : (∫ z, (z ^ 2) ^ k ∂ν) =
      15 / ((2 * (k : ℝ) + 1) * (2 * k + 3) * (2 * k + 5)) :=
    (self_even_moments a ha k).2.1
  have he' : f =ᵐ[ν] fun z => A * (z ^ 2) ^ 0 + B * (z ^ 2) ^ 1 + C * (z ^ 2) ^ 2 +
      D * (z ^ 2) ^ 3 + E * (z ^ 2) ^ 4 := (self_angular_poles a ha).1.mono he
  rw [integral_congr_ae he']
  have hi {g : ℝ → ℝ} (hg : Continuous g) : Integrable g ν :=
    self_pair_integrable a ha hg.continuousOn
  rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  simp only [integral_const_mul, h]
  rw [← hw]
  push_cast
  ring

/-- Squared norms and unnormalized pairings for the cubic profiles. -/
theorem self_odd_profile_moments (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let r := fun z => Real.sqrt (s z)
    let p₀ := fun z : ℝ => z * (z ^ 2 - 1 / 3)
    let p₂ := fun z => s z * z
    let p₁ := fun z => r z * (z ^ 2 - 1 / 9)
    let p₃ := fun z => r z ^ 3
    (∫ z, p₀ z ^ 2 ∂ν) = 4 / 693 ∧ (∫ z, p₂ z ^ 2 ∂ν) = 16 / 231 ∧
    (∫ z, s z * p₀ z * p₂ z ∂ν) = -64 / 9009 ∧
    (∫ z, p₁ z ^ 2 ∂ν) = 32 / 2079 ∧ (∫ z, p₃ z ^ 2 ∂ν) = 480 / 693 ∧
    (∫ z, s z * p₁ z * p₃ z ∂ν) = -640 / 27027 := by
  intro ν s r p₀ p₂ p₁ p₃
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine odd_radial_poly a ha 0 (1 / 9) (-2 / 3) 1 0 ?_ (by norm_num)
    intro z _
    unfold p₀
    ring
  · refine odd_radial_poly a ha 0 1 (-2) 1 0 ?_ (by norm_num)
    intro z _
    unfold p₂ s
    ring
  · refine odd_radial_poly a ha 0 (-1 / 3) (5 / 3) (-7 / 3) 1 ?_ (by norm_num)
    intro z _
    unfold p₀ p₂ s
    ring
  · refine odd_radial_poly a ha (1 / 81) (-19 / 81) (11 / 9) (-1) 0 ?_ (by norm_num)
    intro z hz
    unfold p₁ r s
    rw [mul_pow, Real.sq_sqrt hz.le]
    ring
  · refine odd_radial_poly a ha 1 (-3) 3 (-1) 0 ?_ (by norm_num)
    intro z hz
    unfold p₃ r s
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hz.le]
    ring
  · refine odd_radial_poly a ha (-1 / 9) (4 / 3) (-10 / 3) (28 / 9) (-1) ?_ (by norm_num)
    intro z hz
    have h : s z * p₁ z * p₃ z = s z * (z ^ 2 - 1 / 9) * (r z ^ 2) ^ 2 := by
      unfold p₁ p₃
      ring
    rw [h, show r z ^ 2 = s z from Real.sq_sqrt hz.le]
    unfold s
    ring

private theorem odd_normalize {u v b : ℝ} (hu : 0 < u) (hv : 0 < v) (d : ℝ)
    (hb : b = -(d * v)) :
    b / Real.sqrt (u * v) = -(d * Real.sqrt (v / u)) := by
  rw [hb, Real.sqrt_mul hu.le, Real.sqrt_div hv.le]
  field_simp
  rw [Real.sq_sqrt hv.le]

/-- Signed inner products for multiplication by the squared radius between
normalized profiles of orders 0 and 2, and of orders 1 and 3. -/
theorem self_odd_overlaps (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let r := fun z => Real.sqrt (s z)
    let M := fun p q : ℝ → ℝ => (∫ z, s z * p z * q z ∂ν) /
      Real.sqrt ((∫ z, p z ^ 2 ∂ν) * (∫ z, q z ^ 2 ∂ν))
    let b₀₂ := M (fun z => z * (z ^ 2 - 1 / 3)) (fun z => s z * z)
    let b₁₃ := M (fun z => r z * (z ^ 2 - 1 / 9)) (fun z => r z ^ 3)
    b₀₂ = -(4 / 39 * Real.sqrt 12) ∧ |b₀₂| < 0.356 ∧
    b₁₃ = -(4 / 117 * Real.sqrt ((480 / 693) / (32 / 2079))) ∧ |b₁₃| < 0.231 := by
  intro ν s r M b₀₂ b₁₃
  obtain ⟨h₀, h₂, h₀₂, h₁, h₃, h₁₃⟩ := self_odd_profile_moments a ha
  have he : b₀₂ = -(4 / 39 * Real.sqrt 12) := by
    unfold b₀₂ M
    rw [h₀₂, h₀, h₂, odd_normalize (by norm_num) (by norm_num) (4 / 39) (by norm_num),
      show (16 / 231 : ℝ) / (4 / 693) = 12 by norm_num]
  have ho : b₁₃ = -(4 / 117 * Real.sqrt ((480 / 693) / (32 / 2079))) := by
    unfold b₁₃ M
    rw [h₁₃, h₁, h₃]
    exact odd_normalize (by norm_num) (by norm_num) _ (by norm_num)
  refine ⟨he, ?_, ho, ?_⟩
  · apply abs_lt_of_sq_lt_sq _ (by norm_num)
    rw [he, neg_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · apply abs_lt_of_sq_lt_sq _ (by norm_num)
    rw [ho, neg_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num

end HarmonicMap
