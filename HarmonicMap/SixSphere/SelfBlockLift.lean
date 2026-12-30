module

public import HarmonicMap.Defs.SelfBlock
import HarmonicMap.SixSphere.SelfBlockGram
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Lifting scalar estimates for (TM)

III.2C.3, `main.tex` lines 11400–11442. The six primitive inputs
and outputs span a finite dimensional real inner product space.
Estimate each scalar coordinate, then sum by Cauchy–Schwarz.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Each primitive block has nonnegative mass. -/
theorem self_block_mass_nonneg {E : Type*} [NormedAddCommGroup E] (x : Fin 3 → E) :
    0 ≤ selfBlockMass x := by
  unfold selfBlockMass
  positivity

private theorem block_mass_sum {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {x : Fin 3 → E} {u : Fin n → Fin 3 → ℝ}
    (h : ∀ j, ‖x j‖ ^ 2 = ∑ k, (u k j) ^ 2) :
    selfBlockMass x = ∑ k, Real.sqrt (selfBlockMass (u k)) ^ 2 := by
  simp_rw [Real.sq_sqrt (self_block_mass_nonneg _)]
  simp only [selfBlockMass, h, Real.norm_eq_abs, sq_abs, sum_add_distrib]

private theorem block_form_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i p : ℕ) (w d e : ℝ) {n : ℕ} {x y : Fin 3 → E} {u v : Fin n → Fin 3 → ℝ}
    (h : ∀ j l, ⟪x j, y l⟫ = ∑ k, u k j * v k l) :
    selfBlockForm i p w d e x y = ∑ k, selfBlockForm i p w d e (u k) (v k) := by
  simp only [selfBlockForm, h, sum_add_distrib, Real.inner_apply, mul_sum]

/-- A scalar matrix estimate lifts to the same estimate with vector entries.
Each scalar coordinate inherits all zero coordinates of the original vectors. -/
theorem self_block_lift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i p : ℕ) (w d e : ℝ) {C : ℝ} (hC : 0 ≤ C) (x y : Fin 3 → E)
    (h : ∀ u v : Fin 3 → ℝ, (∀ j, x j = 0 → u j = 0) → (∀ j, y j = 0 → v j = 0) →
      |selfBlockForm i p w d e u v| ≤ C * Real.sqrt (selfBlockMass u) *
        Real.sqrt (selfBlockMass v)) :
    |selfBlockForm i p w d e x y| ≤ C * Real.sqrt (selfBlockMass x) *
      Real.sqrt (selfBlockMass y) := by
  obtain ⟨n, u, v, hu, hv, hm, hn, hf⟩ := self_block_gram x y
  rw [block_form_sum i p w d e hf, block_mass_sum hm, block_mass_sum hn, mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_mul_le_sqrt_mul_sqrt univ (fun k => Real.sqrt (selfBlockMass (u k)))
      (fun k => Real.sqrt (selfBlockMass (v k)))) hC))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  exact h _ _ (fun j hj => hu j hj k) (fun j hj => hv j hj k)

end HarmonicMap
