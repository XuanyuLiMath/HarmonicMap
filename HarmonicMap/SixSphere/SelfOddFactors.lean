module

public import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial moments for the two cubic blocks

III.3B.1, `main.tex` lines 12161–12199. The squared masses of the radial factors and their products
with the weight `1 - z²`. The height law already includes the normalized measure of the six-sphere.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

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

end HarmonicMap
