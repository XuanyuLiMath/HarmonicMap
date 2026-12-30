module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated square estimates for the averages

III.4D.2–3 of `main.tex`. Integrate a positive semidefinite
two-by-two form to allow distinct weights on its diagonal.
The argument includes a vanishing diagonal.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- A signed mixed term is absorbed by the two diagonal terms. -/
theorem self_xo_young {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c ^ 2 ≤ 4 * a * b) : 0 ≤ a + c + b := by
  have hs : c ^ 2 ≤ (a + b) ^ 2 := by linarith only [h, sq_nonneg (a - b)]
  have hp := (sq_le_sq₀ (abs_nonneg c) (add_nonneg ha hb)).mp
    ((sq_abs c).le.trans hs)
  linarith only [(abs_le.mp hp).1]

/-- Cauchy for signed pairings bounded by a product of two integrable densities. -/
theorem self_xo_cauchy {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g p : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hp : Integrable p ν)
    (h : ∀ᵐ z ∂ν, 0 ≤ f z ∧ 0 ≤ g z ∧ p z ^ 2 ≤ f z * g z) :
    (∫ z, p z ∂ν) ^ 2 ≤ (∫ z, f z ∂ν) * ∫ z, g z ∂ν := by
  have hq (x : ℝ) : 0 ≤ (∫ z, f z ∂ν) * (x * x) + (2 * (∫ z, p z ∂ν)) * x +
      ∫ z, g z ∂ν := by
    have hi : Integrable (fun z => f z * (x * x) + 2 * p z * x) ν :=
      (hf.mul_const _).add ((hp.const_mul 2).mul_const x)
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (hf.mul_const _) ((hp.const_mul 2).mul_const x), ← integral_add hi hg]
    refine integral_nonneg_of_ae ?_
    filter_upwards [h] with z hz
    refine self_xo_young (mul_nonneg hz.1 (mul_self_nonneg _)) hz.2.1 ?_
    linarith only [mul_le_mul_of_nonneg_right hz.2.2 (sq_nonneg x)]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

end HarmonicMap
