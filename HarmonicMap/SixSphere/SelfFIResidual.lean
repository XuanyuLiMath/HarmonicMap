module

public import HarmonicMap.SixSphere.SelfFIQuadratic
import Mathlib.Tactic.Positivity

/-!
# Norm and signed pairing of the residual

III.3D.1, `main.tex` lines 12946–12978. Only the error beyond
the central coefficient is estimated by Cauchy–Schwarz in the
pairing with the centered squared amplitudes.
-/

open Finset

public section

namespace HarmonicMap

/-- The residual bounds in (FI3), without dividing by the spread. -/
theorem self_fi_residual (δ q R : Fin 6 → ℝ) {v : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (hv' : v < 0.059) (hq : ∀ i, |q i| ≤ 0.65)
    (hr : ∑ i, R i ^ 2 ≤ (0.053 * Real.sqrt (7 * v)) ^ 2) :
    let m := Real.sqrt v
    let z := Real.sqrt (7 * v)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let D := fun i => 3.86 * (δ i ^ 2 - 7 * v / 6) + (q i * δ i ^ 2 + R i)
    (∑ i, δ i * D i) ≤ (3.86 * η + (1.47 * m + 0.053)) * (7 * v) ∧
      (∑ i, D i ^ 2) ≤ ((9.1 * m + 0.053) * z) ^ 2 := by
  intro m z η D
  have hz : z ^ 2 = 7 * v := Real.sq_sqrt (hv ▸ sum_nonneg fun _ _ => sq_nonneg _)
  let X := fun i => 3.86 * (δ i ^ 2 - 7 * v / 6)
  let Y := fun i => q i * δ i ^ 2 + R i
  obtain ⟨hx, hq', he⟩ := self_fi_quadratic δ q hδ hv hv' hq
  have hy : ∑ i, Y i ^ 2 ≤ ((1.47 * m + 0.053) * z) ^ 2 := by
    rw [add_mul]
    exact self_fi_add (fun i => q i * δ i ^ 2) R (by positivity) (by positivity) hq' hr
  have hδ' : ∑ i, δ i ^ 2 ≤ z ^ 2 := (hv.trans hz.symm).le
  constructor
  · have hp := self_fi_pair δ Y (by positivity) (by positivity) hδ' hy
    have hd (i) : δ i * D i = δ i * X i + δ i * Y i := mul_add _ _ _
    have he' : ∑ i, δ i * X i = 3.86 * η * (7 * v) := he
    rw [sum_congr rfl (fun i _ => hd i), sum_add_distrib, he', add_mul]
    refine add_le_add le_rfl (hp.trans_eq ?_)
    rw [mul_left_comm, ← sq, hz]
  · rw [show (9.1 * m + 0.053) * z = 7.63 * m * z + (1.47 * m + 0.053) * z by ring]
    exact self_fi_add X Y (by positivity) (by positivity) hx hy

end HarmonicMap
