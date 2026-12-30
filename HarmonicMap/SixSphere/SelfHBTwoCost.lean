module

public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The integral costs of the angular quadratic

III.5D.2 and III.6A.1 of `main.tex`. The shifted energy for (OC1) uses 24 and
the even charge in (EC3) uses 1.52 + c. Both start with
the full angular and radial energy.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- The odd and even integrands as linear combinations of mass and energy. -/
theorem self_hb_two_cost {ν : Measure ℝ} {m d : ℝ → ℝ}
    (im : Integrable m ν) (c a₀ : ℝ) :
    let s := fun t : ℝ => 1 - t ^ 2
    let A := fun t => (d t + 12 * m t) / s t
    let I := fun t => a₀ * ((12 / s t - 1.52 - c) * m t + d t / s t)
    let J := fun t => (d t + (12 - 24 * s t) * m t) / s t
    let M := ∫ t, m t ∂ν
    let E := ∫ t, A t ∂ν
    (∀ᵐ t ∂ν, 0 < s t) → Integrable A ν →
      Integrable I ν ∧ (∫ t, I t ∂ν) = a₀ * (E - (1.52 + c) * M) ∧
      Integrable J ν ∧ (∫ t, J t ∂ν) = E - 24 * M := by
  intro s A I J M E hs ia
  have hi : I = fun t => a₀ * (A t - (1.52 + c) * m t) := by
    funext t
    unfold I A
    ring
  have hj : J =ᵐ[ν] fun t => A t - 24 * m t := by
    filter_upwards [hs] with t ht
    unfold J A
    field_simp
    ring
  have ib : Integrable (fun t => A t - (1.52 + c) * m t) ν := ia.sub (im.const_mul _)
  have id' : Integrable (fun t => A t - 24 * m t) ν := ia.sub (im.const_mul _)
  rw [hi]
  refine ⟨ib.const_mul _, ?_, id'.congr hj.symm, ?_⟩
  · rw [integral_const_mul, integral_sub ia (im.const_mul _), integral_const_mul]
  · rw [integral_congr_ae hj, integral_sub ia (im.const_mul _), integral_const_mul]

end HarmonicMap
