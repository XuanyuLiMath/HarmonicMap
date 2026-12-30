module

public import HarmonicMap.SixSphere.SelfGapRadius
import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfAngularPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The angular-one cubic and quintic profiles

III.3B.3, `main.tex` lines 12310–12340, (DE5). Inner products use the
even height moments with one squared radius. The means instead use
the first, third and fifth powers of the radius.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem odd_weighted_moment (a : 𝔼) (ha : ‖a‖ = 1)
    (A B C D E : ℝ) {f : ℝ → ℝ} {w : ℝ}
    (he : ∀ z : ℝ, f z = Real.sqrt (1 - z ^ 2) ^ 2 *
      (A + B * z ^ 2 + C * (z ^ 2) ^ 2 + D * (z ^ 2) ^ 3 + E * (z ^ 2) ^ 4))
    (hw : A * (6 / 7) + B * (2 / 21) + C * (2 / 77) + D * (10 / 1001) +
      E * (2 / 429) = w) :
    (∫ z, f z ∂(μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))) = w := by
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let W := fun (k : ℕ) (z : ℝ) => (1 - z ^ 2) * (z ^ 2) ^ k
  have hi {g : ℝ → ℝ} (hg : Continuous g) : Integrable g ν :=
    self_pair_integrable a ha hg.continuousOn
  have hm (k : ℕ) : (∫ z, (z ^ 2) ^ k ∂ν) =
      15 / ((2 * (k : ℝ) + 1) * (2 * k + 3) * (2 * k + 5)) :=
    (self_even_moments a ha k).2.1
  have step (k : ℕ) : (∫ z, W k z ∂ν) =
      (∫ z, (z ^ 2) ^ k ∂ν) - ∫ z, (z ^ 2) ^ (k + 1) ∂ν := by
    rw [← integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    unfold W
    rw [pow_succ]
    ring
  have h : f =ᵐ[ν] fun z => A * W 0 z + B * W 1 z + C * W 2 z + D * W 3 z + E * W 4 z := by
    filter_upwards [(self_gap_radius a ha).2.2] with z hz
    rw [he, hz]
    unfold W
    ring
  have hc (k : ℕ) : Continuous (W k) := by unfold W; fun_prop
  rw [integral_congr_ae h, integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  simp only [integral_const_mul, step, hm]
  rw [← hw]
  push_cast
  ring

private theorem odd_profile_gram (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let p := fun z => r z * (z ^ 2 - 1 / 9)
    let q := fun z => r z * ((z ^ 2) ^ 2 - 6 * z ^ 2 / 13 + 3 / 143)
    (∫ z, p z ^ 2 ∂ν) = 32 / 2079 ∧
    (∫ z, q z ^ 2 ∂ν) = 32 / 2079 * (216 / 5577) ∧
    (∫ z, r z * p z ∂ν) = 0 ∧ (∫ z, r z * q z ∂ν) = 0 ∧ (∫ z, p z * q z ∂ν) = 0 := by
  intro ν r p q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine odd_weighted_moment a ha (1 / 81) (-2 / 9) 1 0 0 ?_ (by norm_num)
    intro z
    unfold p r
    ring
  · refine odd_weighted_moment a ha (9 / 20449) (-36 / 1859) (474 / 1859) (-12 / 13) 1
      ?_ (by norm_num)
    intro z
    unfold q r
    ring
  · refine odd_weighted_moment a ha (-1 / 9) 1 0 0 0 ?_ (by norm_num)
    intro z
    unfold p r
    ring
  · refine odd_weighted_moment a ha (3 / 143) (-6 / 13) 1 0 0 ?_ (by norm_num)
    intro z
    unfold q r
    ring
  · refine odd_weighted_moment a ha (-1 / 429) (31 / 429) (-67 / 117) 1 0 ?_ (by norm_num)
    intro z
    unfold p q r
    ring

private theorem odd_profile_means (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let M := 75 * Real.pi / 256
    (∫ z, r z * (z ^ 2 - 1 / 9) ∂ν) = M / 72 ∧
      (∫ z, r z * ((z ^ 2) ^ 2 - 6 * z ^ 2 / 13 + 3 / 143) ∂ν) = 9 * M / 11440 := by
  intro ν r M
  let Z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
  have hz : AEMeasurable Z μ := (continuous_subtype_val.inner continuous_const).aemeasurable
  have cr : Continuous r := by unfold r; fun_prop
  have hi {g : ℝ → ℝ} (hg : Continuous g) : Integrable g ν :=
    self_pair_integrable a ha hg.continuousOn
  have step (k : ℕ) : (∫ z, r z ^ (k + 2) ∂ν) =
      (6 + (k : ℝ)) / (7 + k) * ∫ z, r z ^ k ∂ν := by
    have hm (m : ℕ) : (∫ z, r z ^ m ∂ν) = ∫ ξ, r (Z ξ) ^ m ∂μ :=
      integral_map hz (cr.pow m).aestronglyMeasurable
    rw [hm, hm]
    have h := (self_angular_powers a ha (j := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).2
    have he : (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by push_cast; rfl
    simpa only [he, Real.rpow_natCast] using h
  obtain ⟨h₁, _, hr⟩ := self_gap_radius a ha
  have h₃ : (∫ z, r z ^ 3 ∂ν) = 7 / 8 * M := by
    have h := step 1
    simp only [pow_one] at h
    change (∫ z, r z ∂ν) = M at h₁
    rw [h₁] at h
    norm_num at h
    exact h
  have h₅ : (∫ z, r z ^ 5 ∂ν) = 63 / 80 * M := by
    have h := step 3
    rw [h₃] at h
    norm_num at h
    linarith only [h]
  change (∫ z, r z ∂ν) = M at h₁
  constructor
  · have he : (fun z => r z * (z ^ 2 - 1 / 9)) =ᵐ[ν] fun z => 8 / 9 * r z - r z ^ 3 := by
      filter_upwards [hr] with z hz'
      change r z ^ 2 = 1 - z ^ 2 at hz'
      rw [show z ^ 2 = 1 - r z ^ 2 by linarith only [hz']]
      ring
    rw [integral_congr_ae he, integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
      integral_const_mul, h₁, h₃]
    ring
  · have he : (fun z => r z * ((z ^ 2) ^ 2 - 6 * z ^ 2 / 13 + 3 / 143)) =ᵐ[ν]
        fun z => 80 / 143 * r z - 20 / 13 * r z ^ 3 + r z ^ 5 := by
      filter_upwards [hr] with z hz'
      change r z ^ 2 = 1 - z ^ 2 at hz'
      rw [show z ^ 2 = 1 - r z ^ 2 by linarith only [hz']]
      ring
    rw [integral_congr_ae he, integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const_mul,
      h₁, h₃, h₅]
    ring

private theorem odd_profile_scale {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hσ₂ : σ ^ 2 = 32 / 2079) :
    let ψ := M / (72 * σ)
    6 * ψ / (7 * M * σ) = 99 / 128 ∧
    ∀ s : ℝ, 0 ≤ s → ∀ b : ℝ, ψ * (Real.sqrt 6 / (7 * M) * (Real.sqrt s * b)) =
      99 / 128 * Real.sqrt (16 * s / 6237) * b := by
  intro ψ
  have hk : 6 * ψ / (7 * M * σ) = 99 / 128 := by
    unfold ψ
    field_simp
    linarith only [hσ₂]
  refine ⟨hk, fun s hs b => ?_⟩
  have h : Real.sqrt (16 * s / 6237) = σ * Real.sqrt 6 * Real.sqrt s / 6 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, div_pow,
      mul_pow, mul_pow, hσ₂, Real.sq_sqrt hs, Real.sq_sqrt (by norm_num)]
    ring
  rw [← hk, h]
  field_simp

/-- The unit profiles, means and orthogonality relations in (DE5). The last
identity gives the diagonal entry of ψ₃ A⁰ for a strong amplitude `b`. -/
theorem self_odd_profiles (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let M := 75 * Real.pi / 256
    let σ₃ := Real.sqrt (32 / 2079)
    let σ₅ := Real.sqrt (32 / 2079 * (216 / 5577))
    let e₃ := fun z => r z * (z ^ 2 - 1 / 9) / σ₃
    let e₅ := fun z => r z * ((z ^ 2) ^ 2 - 6 * z ^ 2 / 13 + 3 / 143) / σ₅
    let ψ₃ := ∫ z, e₃ z ∂ν
    let ψ₅ := ∫ z, e₅ z ∂ν
    σ₃ ^ 2 = 32 / 2079 ∧ σ₅ ^ 2 / σ₃ ^ 2 = 216 / 5577 ∧
    (∫ z, e₃ z ^ 2 ∂ν) = 1 ∧ (∫ z, e₅ z ^ 2 ∂ν) = 1 ∧
    (∫ z, r z * e₃ z ∂ν) = 0 ∧ (∫ z, r z * e₅ z ∂ν) = 0 ∧
    (∫ z, e₃ z * e₅ z ∂ν) = 0 ∧
    ψ₃ = M / (72 * σ₃) ∧ ψ₅ = 9 * M / (11440 * σ₅) ∧
    6 * ψ₃ / (7 * M * σ₃) = 99 / 128 ∧
    ∀ s : ℝ, 0 ≤ s → ∀ b : ℝ, ψ₃ * (Real.sqrt 6 / (7 * M) * (Real.sqrt s * b)) =
      99 / 128 * Real.sqrt (16 * s / 6237) * b := by
  intro ν r M σ₃ σ₅ e₃ e₅ ψ₃ ψ₅
  obtain ⟨h₃, h₅, hr₃, hr₅, h₃₅⟩ := odd_profile_gram a ha
  obtain ⟨hm₃, hm₅⟩ := odd_profile_means a ha
  have hs₃ : σ₃ ^ 2 = 32 / 2079 := Real.sq_sqrt (by norm_num)
  have hs₅ : σ₅ ^ 2 = 32 / 2079 * (216 / 5577) := Real.sq_sqrt (by norm_num)
  have hp : ψ₃ = M / (72 * σ₃) := by
    unfold ψ₃ e₃
    rw [integral_div, hm₃, div_div]
  refine ⟨hs₃, ?_, ?_, ?_, ?_, ?_, ?_, hp, ?_, ?_⟩
  · rw [hs₃, hs₅]
    norm_num
  · simp only [e₃, div_pow, integral_div]
    rw [h₃, hs₃]
    norm_num
  · simp only [e₅, div_pow, integral_div]
    rw [h₅, hs₅]
    norm_num
  · simp only [e₃, ← mul_div_assoc, integral_div]
    rw [hr₃, zero_div]
  · simp only [e₅, ← mul_div_assoc, integral_div]
    rw [hr₅, zero_div]
  · simp only [e₃, e₅, div_mul_div_comm, integral_div]
    rw [h₃₅, zero_div]
  · unfold ψ₅ e₅
    rw [integral_div, hm₅, div_div]
  · rw [hp]
    exact odd_profile_scale (by unfold M; positivity) (by unfold σ₃; positivity) hs₃

end HarmonicMap
