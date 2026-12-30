module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Splitting the integrated adjacent terms

III.2B.3, `main.tex` lines 11106–11123. Subtract the linear contribution
on each slice before isolating its prescribed mean.
-/

open MeasureTheory Filter

public section

namespace HarmonicMap

/-- Separate the mean, the remaining linear terms and the adjacent angular terms in (2B.2). -/
theorem self_adjacent_totals {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure ℝ} {σ : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {L A : ℝ → Ω → ℝ} {f g : ℝ → ℝ} {m : ℝ} (c : ℝ)
    (iL : Integrable (fun q : ℝ × Ω => L q.1 q.2) (ν.prod σ))
    (hi : ∀ᵐ t ∂ν, Integrable (fun w => L t w + A t w) σ)
    (hi' : Integrable (fun t => ∫ w, L t w + A t w ∂σ) ν)
    (hf : Integrable f ν) (hm : (∫ t, f t ∂ν) = m)
    (hL : ∀ᵐ t ∂ν, (∫ w, L t w ∂σ) = c * f t + g t) :
    Integrable g ν ∧ Integrable (fun t => ∫ w, A t w ∂σ) ν ∧
      (∫ t, ∫ w, L t w + A t w ∂σ ∂ν) =
        c * m + (∫ t, g t ∂ν) + ∫ t, ∫ w, A t w ∂σ ∂ν := by
  have il : Integrable (fun t => ∫ w, L t w ∂σ) ν := iL.integral_prod_left
  have ig : Integrable g ν := by
    refine (il.sub' (hf.const_mul c)).congr ?_
    filter_upwards [hL] with t ht
    exact congrArg (· - c * f t) ht |>.trans (add_sub_cancel_left _ _)
  have he : (fun t => ∫ w, L t w + A t w ∂σ) =ᵐ[ν] fun t =>
      (∫ w, L t w ∂σ) + ∫ w, A t w ∂σ := by
    filter_upwards [hi, iL.prod_right_ae] with t ht hlt
    change Integrable (L t) σ at hlt
    have hat : Integrable (A t) σ := by
      refine (ht.sub' hlt).congr (Eventually.of_forall fun w => ?_)
      exact add_sub_cancel_left _ _
    exact integral_add hlt hat
  have ia : Integrable (fun t => ∫ w, A t w ∂σ) ν := by
    refine (hi'.sub' il).congr ?_
    filter_upwards [he] with t ht
    exact congrArg (· - ∫ w, L t w ∂σ) ht |>.trans (add_sub_cancel_left _ _)
  have he' : (fun t => ∫ w, L t w ∂σ) =ᵐ[ν] fun t => c * f t + g t := hL
  refine ⟨ig, ia, ?_⟩
  rw [integral_congr_ae he, integral_add il ia, integral_congr_ae he',
    integral_add (hf.const_mul c) ig, integral_const_mul, hm]

end HarmonicMap
