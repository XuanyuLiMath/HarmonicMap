module

public import HarmonicMap.SixSphere.SelfOddSymTrace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The trace and trace-free pieces of the even radial cubic

III.3B.1, `main.tex` lines 12163–12193. The weak slice contains two
copies of the strong trace. The trace-free part of the strong cubic
has zero total mixed pairing, while its weighted pairing survives in
the angular-one and angular-three block of (3B.1).
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "L" => Fin.last 6

/-- Slice norms of a symmetric trace-free cubic even under the last reflection. -/
theorem self_odd_even_block {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Fin 7 → Fin 7 → Fin 7 → E)
    (hs : ∀ i j k, F i j k = F j i k) (ht : ∀ i j k, F i j k = F i k j)
    (htr : ∀ i, ∑ j, F i j j = 0)
    (h₁ : ∀ i j : Fin 6, F i.castSucc j.castSucc L = 0)
    (h₂ : F L L L = 0) (δ : Fin 6 → ℝ) (hd : ∑ i, δ i = 0) :
    let S := fun i => ∑ j, ∑ k, ‖F i j k‖ ^ 2
    let z := fun i : Fin 6 => F i.castSucc L L
    let A := fun i j k : Fin 6 => F i.castSucc j.castSucc k.castSucc
    let K := fun i j k : Fin 6 => (if i = j then z k else 0) +
      (if i = k then z j else 0) + (if j = k then z i else 0)
    let B := fun i j k => A i j k + (8 : ℝ)⁻¹ • K i j k
    let n := ∑ i, ∑ j, ∑ k, ‖B i j k‖ ^ 2
    let Z := ∑ i, ‖z i‖ ^ 2
    (∀ i j k, B i j k = B j i k) ∧ (∀ i j k, B i j k = B i k j) ∧
    (∀ i, ∑ j, B i j j = 0) ∧ (∑ i, S i) = n + 27 / 8 * Z ∧ S L = 2 * Z ∧
    (∑ i : Fin 6, δ i * S i.castSucc) =
      (∑ i, δ i * (∑ j, ∑ k, ‖B i j k‖ ^ 2)) -
      (∑ i, δ i * (∑ k, ⟪B i i k, z k⟫)) / 2 + 19 / 16 * (∑ i, δ i * ‖z i‖ ^ 2) := by
  intro S z A K B n Z
  have h₃ (i j : Fin 6) : F i.castSucc L j.castSucc = 0 := (ht _ _ _).trans (h₁ i j)
  have h₄ (i j : Fin 6) : F L i.castSucc j.castSucc = 0 := (hs _ _ _).trans (h₃ i j)
  have h₅ (i : Fin 6) : F L i.castSucc L = z i := hs _ _ _
  have h₆ (i : Fin 6) : F L L i.castSucc = z i := (ht _ _ _).trans (h₅ i)
  have hl : S L = 2 * Z := by
    unfold S Z
    simp only [Fin.sum_univ_castSucc (n := 6), h₄, h₅, h₆, h₂, norm_zero,
      zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_add, add_zero, two_mul]
  have hA (i : Fin 6) : (∑ j, A i j j) + z i = 0 := by
    have h := htr i.castSucc
    rw [Fin.sum_univ_castSucc] at h
    exact h
  obtain ⟨hsB, htB, htrB, hnorm⟩ := self_odd_sym_trace A (fun _ _ _ => hs _ _ _)
    (fun _ _ _ => ht _ _ _) z hA
  have hrow (i : Fin 6) : S i.castSucc =
      (∑ j, ∑ k, ‖B i j k‖ ^ 2) - (∑ k, ⟪B i i k, z k⟫) / 2 + Z / 32 +
        19 / 16 * ‖z i‖ ^ 2 := by
    have he : S i.castSucc = (∑ j, ∑ k, ‖A i j k‖ ^ 2) + ‖z i‖ ^ 2 := by
      unfold S
      simp only [Fin.sum_univ_castSucc (n := 6), h₁, h₃, norm_zero,
        zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_add, add_zero]
      rfl
    rw [he, hnorm]
    unfold B K Z
    ring
  refine ⟨hsB, htB, htrB, ?_, hl, ?_⟩
  · have hc : (∑ i, ∑ k, ⟪B i i k, z k⟫) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun k _ => ?_
      have h : ∑ i, B i i k = 0 := by
        refine (sum_congr rfl fun i _ => ?_).trans (htrB k)
        exact (htB i i k).trans (hsB i k i)
      rw [← sum_inner, h, inner_zero_left]
    rw [Fin.sum_univ_castSucc S, hl]
    simp only [hrow, sum_add_distrib, sum_sub_distrib, ← sum_div, hc, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
    unfold n Z
    ring
  · have he (i : Fin 6) : δ i * S i.castSucc =
        δ i * (∑ j, ∑ k, ‖B i j k‖ ^ 2) - δ i * (∑ k, ⟪B i i k, z k⟫) / 2 +
          δ i * (Z / 32) + 19 / 16 * (δ i * ‖z i‖ ^ 2) := by
      rw [hrow]
      ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, hd, zero_mul,
      add_zero, ← mul_sum]

end HarmonicMap
