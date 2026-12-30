module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The mixed moment and the shifted mean

III.3E.4, `main.tex` lines 13355–13371. Cauchy–Schwarz controls
the mixed terms of (M.8) and yields the reverse triangle inequality
for the mean μ = v − 0.2 b.
-/

open Finset

public section

namespace HarmonicMap

/-- The absolute mixed sum and the squared lower bound for the mean in (M.8). -/
theorem self_moment_eight_mean (b v : Fin 6 → ℝ) :
    let X := Real.sqrt (∑ i, b i ^ 2)
    let V := Real.sqrt (∑ i, v i ^ 2)
    (∑ i, |b i * v i|) ≤ X * V ∧ (V - 0.2 * X) ^ 2 ≤ ∑ i, (v i - 0.2 * b i) ^ 2 := by
  intro X V
  have h : (∑ i, |b i * v i|) ≤ X * V := by
    simpa only [X, V, abs_mul, sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |b i|) (fun i => |v i|)
  refine ⟨h, ?_⟩
  have hb : X ^ 2 = ∑ i, b i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hv : V ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hc : (∑ i, b i * v i) ≤ X * V := (sum_le_sum fun _ _ => le_abs_self _).trans h
  have he (i) : (v i - 0.2 * b i) ^ 2 =
      v i ^ 2 - 0.4 * (b i * v i) + 0.04 * b i ^ 2 := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith only [hb, hv, hc]

end HarmonicMap
