module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The two current zeros and the angular mean

III.2B.3, `main.tex` lines 11113–11151. The two strong moment
profiles have different radial coefficients. Their angular means
are integrable and each has zero integral on the full cylinder.
-/

open MeasureTheory Filter

public section

namespace HarmonicMap

/-- Add both currents and discard the angular first harmonic with zero mean. -/
theorem self_adjacent_integral {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure ℝ} {σ : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {R W V A : ℝ → Ω → ℝ} {θ : Ω → ℝ} (f : ℝ → ℝ)
    (iR : Integrable (fun q : ℝ × Ω => R q.1 q.2) (ν.prod σ))
    (hW : (∀ᵐ t ∂ν, Integrable (W t) σ) ∧
      Integrable (fun t => ∫ w, W t w ∂σ) ν ∧ (∫ t, ∫ w, W t w ∂σ ∂ν) = 0)
    (hV : (∀ᵐ t ∂ν, Integrable (V t) σ) ∧
      Integrable (fun t => ∫ w, V t w ∂σ) ν ∧ (∫ t, ∫ w, V t w ∂σ ∂ν) = 0)
    (iθ : Integrable θ σ) (hθ : (∫ w, θ w ∂σ) = 0)
    (hA : ∀ᵐ t ∂ν, ∀ w, R t w + W t w + V t w - f t * θ w = A t w) :
    (∀ᵐ t ∂ν, Integrable (A t) σ) ∧ Integrable (fun t => ∫ w, A t w ∂σ) ν ∧
      (∫ t, ∫ w, R t w ∂σ ∂ν) = ∫ t, ∫ w, A t w ∂σ ∂ν := by
  have h : ∀ᵐ t ∂ν, Integrable (A t) σ ∧ (∫ w, A t w ∂σ) =
      (∫ w, R t w ∂σ) + (∫ w, W t w ∂σ) + ∫ w, V t w ∂σ := by
    filter_upwards [iR.prod_right_ae, hW.1, hV.1, hA] with t ir iw iv he
    have h₁ : Integrable (fun w => R t w + W t w) σ := ir.add iw
    have h₂ : Integrable (fun w => R t w + W t w + V t w) σ := h₁.add iv
    rw [← funext he]
    refine ⟨h₂.sub (iθ.const_mul _), ?_⟩
    change Integrable (R t) σ at ir
    rw [integral_sub h₂ (iθ.const_mul _), integral_add h₁ iv, integral_add ir iw,
      integral_const_mul, hθ, mul_zero, sub_zero]
  have hi : Integrable (fun t => (∫ w, R t w ∂σ) + ∫ w, W t w ∂σ) ν :=
    iR.integral_prod_left.add hW.2.1
  have he : (fun t => ∫ w, A t w ∂σ) =ᵐ[ν] fun t =>
      (∫ w, R t w ∂σ) + (∫ w, W t w ∂σ) + ∫ w, V t w ∂σ :=
    h.mono fun _ h₀ => h₀.2
  refine ⟨h.mono fun _ h₀ => h₀.1, (hi.add hV.2.1).congr he.symm, ?_⟩
  have ir : Integrable (fun t => ∫ w, R t w ∂σ) ν := iR.integral_prod_left
  rw [integral_congr_ae he, integral_add hi hV.2.1, integral_add ir hW.2.1,
    hW.2.2, hV.2.2, add_zero, add_zero]

end HarmonicMap
