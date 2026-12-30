module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Combining the first harmonic with the mean term

III.3E.6, `main.tex` lines 13511–13530. Remove the scalar
matrix from the pairing before using the centered square
identity, so the two linear coefficients stay signed.
-/

open Finset

public section

namespace HarmonicMap

private theorem moment_eleven_center {s ρ M δ D : ℝ} (hr : 0 < ρ)
    (he : 2 * ρ * M = s * δ - D) :
    8 * M = 4 * s / ρ * δ - 4 / ρ * D := by
  rw [show 4 * s / ρ * δ - 4 / ρ * D = 4 / ρ * (s * δ - D) by ring, ← he]
  field_simp
  ring

/-- Exact sum of the degree-one pairing and the signed mean source in (M.2). -/
theorem self_moment_eleven_merge (E : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (ht : ∀ r, (∑ i, E r i i) = 0)
    (α δ D μ t d : Fin 6 → ℝ) {s ρ : ℝ} (hr : 0 < ρ)
    (he : ∀ i, 2 * ρ * (α i - ρ) = s * δ i - D i) :
    let c := 1 / Real.sqrt (63 / 2)
    let w := fun i => 4 * s / ρ * t i - 36 * μ i
    let z := fun i => 4 * s / ρ * t i - 224 / 9 * μ i
    let p := fun i => -(4 / ρ) * t i
    c * (∑ r, ∑ i, (8 * t r * α i * E r i i +
      ((8 * t i + 0 * d i) * α r - 8 * t i * α i) * E r i r)) +
    c * (∑ r, ∑ i, (-36 * μ r * δ i * E r i i + (-224 / 9) * (δ r - δ i) * μ i * E r i r)) =
    c * (∑ r, ∑ i, (δ i * w r * E r i i + (δ r - δ i) * z i * E r i r)) +
    c * (∑ r, ∑ i, (D i * p r * E r i i + (D r - D i) * p i * E r i r)) := by
  intro c w z p
  have hα (i) : 8 * α i = 8 * ρ + (4 * s / ρ * δ i - 4 / ρ * D i) := by
    rw [← moment_eleven_center hr (he i)]
    ring
  rw [← mul_add, ← mul_add]
  congr 1
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  refine Eq.trans ?_ (add_zero _)
  conv_rhs => rw [← mul_zero (8 * ρ * t r), ← ht r, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [w, z, p, zero_mul, add_zero]
  linear_combination (t r * E r i i - t i * E r i r) * hα i + (t i * E r i r) * hα r

end HarmonicMap
