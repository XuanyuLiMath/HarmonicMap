module

public import HarmonicMap.SixSphere.SelfFIAlignmentTerms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total cubic alignment error

III.3D.1, `main.tex` lines 12977–12994. Combine the three norm
estimates before subtracting the mean of the residual array.
-/

open Finset

public section

namespace HarmonicMap

/-- The three alignment errors have combined norm at most 12.01 √n p. -/
theorem self_fi_alignment_sum (a t δ : Fin 6 → ℝ) {p n v L : ℝ}
    (ht : ∑ i, t i = 0) (hδ : ∑ i, δ i = 0) (hn : ∑ i, t i ^ 2 = n)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (hv' : v < 0.059) (ha : ∀ i, |a i| ≤ 1.325)
    (hL : |L| ≤ 15.4) (hp : 0 ≤ p) (hn' : n ≤ 0.1255 * p ^ 2)
    (hm : Real.sqrt v ≤ 0.325 * p) (hr : Real.sqrt (7 * v) ≤ 2.43 * Real.sqrt n) :
    let m₂ : ℝ := 4.5 - 99 / 128 * (38 / 13)
    let R := fun i => L * (t i ^ 2 - n / 6) + m₂ * (t i * δ i) + 2.660625 * (a i * δ i ^ 2)
    ∑ i, R i ^ 2 ≤ (12.01 * (Real.sqrt n * p)) ^ 2 := by
  intro m₂ R
  have hn₀ : 0 ≤ n := hn ▸ sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := self_fi_alignment_first t ht hn hL hn'
  have h₂ := self_fi_alignment_middle t δ ht hδ hn hv hm
  have h₃ := self_fi_alignment_last a δ hδ hv hv' ha hn₀ hm hr
  have h₁₂ := self_fi_add _ _ (by positivity) (by positivity) h₁ h₂
  refine (self_fi_add _ _ (by positivity) (by positivity) h₁₂ h₃).trans_eq ?_
  ring

end HarmonicMap
