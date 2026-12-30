module

public import HarmonicMap.SixSphere.SelfRERho
import Mathlib.Tactic.Linarith

/-!
# The weighted first moment in the cubic trace estimate

III.3A.3 and III.3D.1, `main.tex` lines 12093–12098 and 12927–12937.
The deviation bound implies a strict lower bound on every strong
axis, so the rationalized moment estimate applies.
-/

open Finset

public section

namespace HarmonicMap

/-- Bounds for T in the trace of the cubic forcing term. -/
theorem self_fi_trace_t (a δ : Fin 6 → ℝ) {ℓ v : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i)
    (ha₀ : ∀ i, 0.75 ≤ a i) (hd : ∀ i, |δ i| < 0.587) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) :
    let T := ∑ i, a i * δ i
    2.91 * v ≤ T ∧ T ≤ 3.85 * v := by
  have hy : 1.15 ≤ (7 - ℓ) / 6 := by linarith only [hl']
  have ha' (i) : 0.75 < a i := by
    refine (ha₀ i).lt_of_ne ?_
    intro he
    have hi := ha i
    rw [← he] at hi
    linarith only [hi, hy, (abs_lt.mp (hd i)).1]
  exact (self_re_t a δ hδ hv ha ha' hy (by linarith only [hl]) hd).2

end HarmonicMap
