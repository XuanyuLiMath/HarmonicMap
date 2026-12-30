module

public import HarmonicMap.SixSphere.SelfZonalParseval
public import HarmonicMap.SixSphere.SelfZonalParity

/-!
# Parity restrictions of Parseval for the weak radial form

III.4A.2–3, `main.tex` lines 13708–13817. Restrict the mass
sum to the parity of the profile.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- For an even profile the even sum accounts for the full mass. -/
theorem self_wr_even_mass (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    HasSum (fun i => selfZonalCoeff ν f (2 * i) ^ 2) (∫ t, f t ^ 2 ∂ν) := by
  intro ν
  have hi : Function.Injective (fun i : ℕ => 2 * i) := mul_right_injective₀ two_ne_zero
  refine (hi.hasSum_iff (f := fun j => selfZonalCoeff ν f j ^ 2) ?_).mpr
    (self_zonal_parseval a ha hf)
  intro j hj
  have ho : Odd j := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k, rfl⟩
    exact hj ⟨k, two_mul k⟩
  rw [(self_zonal_even a ha he j ho).1, zero_pow (by decide : 2 ≠ 0)]

/-- For an odd profile the odd sum accounts for the full mass. -/
theorem self_wr_odd_mass (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    HasSum (fun i => selfZonalCoeff ν f (2 * i + 1) ^ 2) (∫ t, f t ^ 2 ∂ν) := by
  intro ν
  have hi : Function.Injective (fun i : ℕ => 2 * i + 1) := fun _ _ h => by simpa using h
  refine (hi.hasSum_iff (f := fun j => selfZonalCoeff ν f j ^ 2) ?_).mpr
    (self_zonal_parseval a ha hf)
  intro j hj
  have ho : Even j := by
    rw [← Nat.not_odd_iff_even]
    rintro ⟨k, rfl⟩
    exact hj ⟨k, rfl⟩
  rw [(self_zonal_odd a ha he j ho).1, zero_pow (by decide : 2 ≠ 0)]

end HarmonicMap
