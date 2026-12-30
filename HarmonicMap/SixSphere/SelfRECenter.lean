module

public import HarmonicMap.Defs.SelfRE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strong rows of the mixed multiplier

III.3A.3, `main.tex` lines 12008–12057. Center each strong row,
remove its angular linear part, then remove the round linear part.
The identities are polynomial and allow all strong axes to coincide.
-/

open Finset

public section

namespace HarmonicMap

/-- The angular cubic row is centered before the linear subtraction. -/
theorem self_re_center (a δ : Fin 6 → ℝ) (hδ : ∑ j, δ j = 0) (i : Fin 6) :
    let S := ∑ j, a j
    let T := ∑ j, a j * δ j
    let Q := fun j => -18 * a i * δ j - 16 * ((δ i - δ j) * a j - (S * δ i - T) / 6)
    ∑ j, Q j = 0 := by
  intro S T Q
  have h : ∑ j, (δ i - δ j) * a j = S * δ i - T := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [mul_comm]
    exact congrArg (S * δ i - ·) (sum_congr rfl fun _ _ => mul_comm _ _)
  simp only [Q, sum_sub_distrib, ← mul_sum, h, hδ, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The centered form of a general row in the strong axes. -/
theorem self_re_center_row (a δ : Fin 6 → ℝ) (hδ : ∑ j, δ j = 0)
    {α : Fin 7 → ℝ} {r : ℝ} (hα : ∀ j : Fin 6, α j.castSucc = r * a j)
    (i : Fin 6) :
    let S := ∑ j, a j
    let T := ∑ j, a j * δ j
    let Q := fun j => -18 * a i * δ j - 16 * ((δ i - δ j) * a j - (S * δ i - T) / 6)
    let b := (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let c := fun j => α i.castSucc * selfREWeight δ j -
      16 * (selfREArray δ j i.castSucc * α j)
    let m := ((∑ j, c j) + 2 * c i.castSucc) / 9
    ∀ y : Fin 7 → ℝ, (∑ j, y j) = 1 →
      (∑ j, c j * y j) - m =
        r * (b * (y (Fin.last 6) - 1 / 9) +
          ∑ j : Fin 6, (Q j - Q i / 4) * y j.castSucc) := by
  intro S T Q b c m y hy
  let K := -11.5 / 7 * a i - 16 / 6 * (S * δ i - T) + Q i / 4
  have hc (j : Fin 6) : c j.castSucc = r * (K + (Q j - Q i / 4)) := by
    simp only [c, K, selfREWeight, selfREArray, Fin.lastCases_castSucc, hα]
    dsimp only [Q]
    ring
  have hl : c (Fin.last 6) = r * (K + b) := by
    simp only [c, K, selfREWeight, selfREArray, Fin.lastCases_last, hα]
    dsimp only [b, Q]
    ring
  have hQ : ∑ j, Q j = 0 := self_re_center a δ hδ i
  have hm : m = r * (K + b / 9) := by
    unfold m
    rw [Fin.sum_univ_castSucc]
    simp only [hc, hl, ← mul_sum, sum_add_distrib, sum_sub_distrib, hQ,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Fin.sum_univ_castSucc] at hy
  rw [Fin.sum_univ_castSucc, hm, hl]
  simp only [hc, mul_assoc, add_mul, sum_add_distrib, ← mul_sum]
  linear_combination (r * K) * hy

end HarmonicMap
