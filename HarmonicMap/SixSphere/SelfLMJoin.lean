module

public import HarmonicMap.Defs.SelfLMForm
import Mathlib.Tactic.Linarith

/-!
# Adding the column estimates in (EV5)

III.6B.2 of `main.tex`. Combine the two scalar harmonic
columns and the six coordinates of the tangential column.
The moment term is paid only once.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Integrate a finite family of additional columns, with one common moment factor. -/
theorem self_lm_join {ν : Measure ℝ} {τ X Y p q : ℝ} {A B : ℝ → ℝ}
    {Z r : Fin 6 → ℝ} {D : Fin 6 → ℝ → ℝ}
    (ha : Integrable A ν ∧ X ≤ (∫ t, A t ∂ν) + 14 * τ * p)
    (hb : Integrable B ν ∧ Y ≤ (∫ t, B t ∂ν) + 14 * τ * q)
    (hd : ∀ i, Integrable (D i) ν ∧ Z i ≤ (∫ t, D i t ∂ν) + 14 * τ * r i) :
    let F := fun t => A t + B t + ∑ i, D i t
    Integrable F ν ∧ X + Y + ∑ i, Z i ≤
      (∫ t, F t ∂ν) + 14 * τ * (q + p + ∑ i, r i) := by
  intro F
  have hi := integrable_finsetSum Finset.univ fun i _ => (hd i).1
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hd i).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  refine ⟨(ha.1.add hb.1).add hi, ?_⟩
  unfold F
  have hab : Integrable (fun t => A t + B t) ν := ha.1.add hb.1
  rw [integral_add hab hi, integral_add ha.1 hb.1,
    integral_finsetSum _ (fun i _ => (hd i).1)]
  linarith only [ha.2, hb.2, h]

end HarmonicMap
