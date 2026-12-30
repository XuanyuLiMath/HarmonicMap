module

public import HarmonicMap.SixSphere.SelfOddTrace
public import HarmonicMap.SixSphere.SelfREWeight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The trace and trace-free pieces of the odd radial cubic

III.3B.1, `main.tex` lines 12163–12193. The seven-direction slice
contains the trace of the strong matrix. Its trace-free part counts
three times in the full tensor and once in the last slice.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "L" => Fin.last 6

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Remove the trace correction in the diagonal form of Ξ₀. -/
theorem self_odd_weights (S : Fin 7 → ℝ) (δ : Fin 6 → ℝ) :
    (∑ i, selfREWeight δ i * S i) =
      11.5 * (S L - (∑ i, S i) / 7) - 18 * ∑ i : Fin 6, δ i * S i.castSucc := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc S]
  simp only [selfREWeight, Fin.lastCases_castSucc, Fin.lastCases_last, sub_mul, mul_assoc,
    sum_sub_distrib, ← mul_sum]
  ring

/-- The slice sums of the symmetric tensor odd under the last reflection. -/
theorem self_odd_block (F : Fin 7 → Fin 7 → Fin 7 → E)
    (hs : ∀ i j k, F i j k = F j i k) (ht : ∀ i j k, F i j k = F i k j)
    (htr : ∀ i, ∑ j, F i j j = 0)
    (h₁ : ∀ i j k : Fin 6, F i.castSucc j.castSucc k.castSucc = 0)
    (h₂ : ∀ i : Fin 6, F i.castSucc L L = 0)
    (δ : Fin 6 → ℝ) (hd : ∑ i, δ i = 0) :
    let S := fun i => ∑ j, ∑ k, ‖F i j k‖ ^ 2
    let A := fun i j : Fin 6 => F i.castSucc j.castSucc L
    let z := F L L L
    let B := fun i j => A i j + (if i = j then (6 : ℝ)⁻¹ • z else 0)
    let n := ∑ i, ∑ j, ‖B i j‖ ^ 2
    (∑ i, S i) = 3 * n + 3 / 2 * ‖z‖ ^ 2 ∧
    S L = n + 7 / 6 * ‖z‖ ^ 2 ∧
    (∑ i : Fin 6, δ i * S i.castSucc) =
      2 * ((∑ i, δ i * (∑ j, ‖B i j‖ ^ 2)) - (∑ i, δ i * ⟪B i i, z⟫) / 3) := by
  intro S A z B n
  have h₃ (i j : Fin 6) : F L i.castSucc j.castSucc = A i j := by
    rw [hs, ht i.castSucc]
  have h₄ (i : Fin 6) : F L i.castSucc L = 0 := (hs _ _ _).trans (h₂ i)
  have h₅ (i : Fin 6) : F L L i.castSucc = 0 := (ht _ _ _).trans (h₄ i)
  have h₆ (i j : Fin 6) : F i.castSucc L j.castSucc = A i j := ht _ _ _
  have hA : (∑ i, A i i) + z = 0 := by
    have h := htr L
    rw [Fin.sum_univ_castSucc] at h
    simp only [h₃] at h
    exact h
  have hrow (i : Fin 6) : S i.castSucc = 2 * ∑ j, ‖A i j‖ ^ 2 := by
    unfold S
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc (n := 6), h₁, h₂, h₆, norm_zero, zero_pow (by decide : 2 ≠ 0),
      sum_const_zero, zero_add, add_zero, two_mul]
    rfl
  have hl : S L = (∑ i, ∑ j, ‖A i j‖ ^ 2) + ‖z‖ ^ 2 := by
    unfold S
    simp only [Fin.sum_univ_castSucc (n := 6), h₃, h₄, h₅, norm_zero,
      zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_add, add_zero]
    rfl
  obtain ⟨hm, hw⟩ := self_odd_trace A z hA δ hd
  change (∑ i, ∑ j, ‖A i j‖ ^ 2) = n + ‖z‖ ^ 2 / 6 at hm
  refine ⟨?_, by linarith only [hl, hm], ?_⟩
  · rw [Fin.sum_univ_castSucc S]
    simp only [hrow, ← mul_sum]
    linarith only [hl, hm]
  · rw [← hw, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hrow, mul_left_comm]

end HarmonicMap
