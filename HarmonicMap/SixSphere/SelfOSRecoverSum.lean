module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Combining the trace and the matrix comparisons

III.5F.1–2 of `main.tex`. The common 0.60 charge
cancels with the 5.72 in the estimate for the two
odd angular interactions. Keep the strong (AW2) term.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- Integrated form of the comparison with (AK1), (WR4) and the spherical contribution. -/
theorem self_os_recover_sum {ν : Measure ℝ} {J A X F U G M : ℝ → ℝ}
    (ij : Integrable J ν) (ia : Integrable A ν) (ix : Integrable X ν)
    (iF : Integrable F ν) (iu : Integrable U ν) (ig : Integrable G ν) (im : Integrable M ν)
    {y δ g h P W T : ℝ}
    (hp : P ≤ (∫ t, A t ∂ν) + W + (8.88 * δ - 1) * (∫ t, F t ∂ν))
    (he : ∀ t, J t + A t + 0.7104 * y * X t + (8.88 * δ - 1) * F t + U t ≤
      G t + (8.88 * (δ + 0.08 * y) + 0.60 * g - h) * M t) :
    (∫ t, J t ∂ν) + P + g * (T - 5.72 * (∫ t, M t ∂ν)) +
      0.7104 * y * (∫ t, X t ∂ν) + (∫ t, U t ∂ν) ≤
      (∫ t, G t ∂ν) + W + g * (T - 5.12 * (∫ t, M t ∂ν)) +
        (8.88 * (δ + 0.08 * y) - h) * (∫ t, M t ∂ν) := by
  let a := 0.7104 * y
  let b := 8.88 * δ - 1
  let c := 8.88 * (δ + 0.08 * y) + 0.60 * g - h
  have i₀ : Integrable (fun t => J t + A t) ν := ij.add ia
  have i₁ : Integrable (fun t => J t + A t + a * X t) ν := i₀.add (ix.const_mul _)
  have i₂ : Integrable (fun t => J t + A t + a * X t + b * F t) ν := i₁.add (iF.const_mul _)
  have h' : (∫ t, J t + A t + a * X t + b * F t + U t ∂ν) ≤ ∫ t, G t + c * M t ∂ν :=
    integral_mono (i₂.add iu) (ig.add (im.const_mul _)) he
  rw [integral_add i₂ iu, integral_add i₁ (iF.const_mul b), integral_add i₀ (ix.const_mul a),
    integral_add ij ia, integral_add ig (im.const_mul c), integral_const_mul,
    integral_const_mul, integral_const_mul] at h'
  unfold a b c at h'
  linarith only [hp, h']

end HarmonicMap
