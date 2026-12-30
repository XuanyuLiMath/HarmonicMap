module

public import HarmonicMap.SixSphere.SpreadBasic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The last two axes in (G10)

In `main.tex` III.1.17, lines 8562–8582, the first five axes give
the variance bound at fixed last pair. Comparing the first four
with their mean at the endpoint also excludes a tie at the sixth axis.
-/

open Finset

public section

namespace HarmonicMap

/-- The pair selected for the two-axis test is separated from the first five axes. -/
theorem self_g_ten_axes {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (ha : Antitone x)
    (hx : ∀ i, 0 ≤ x i) (hd : spread x < 0.25) (hl : x (Fin.last 6) < 0.16)
    (h₆ : x 5 ≤ 0.53) :
    let a := x 5
    let l := x (Fin.last 6)
    let b := a + l
    0.26 ≤ a ∧ 0.418 ≤ b ∧ b ≤ 0.69 ∧ a < x 4 ∧
      (2 - b) ^ 2 / 10 + (a - l) ^ 2 / 14 ≤ spread x := by
  intro a l b
  have hv : (2 - b) ^ 2 / 10 + (a - l) ^ 2 / 14 ≤ spread x := by
    let y := fun i : Fin 5 => x i.castSucc.castSucc - 1
    have hy : ∑ i, y i = 2 - b := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hs
      change (∑ i : Fin 5, x i.castSucc.castSucc) + a + l = 7 at hs
      simp only [y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, mul_one, b]
      linarith only [hs]
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := y)
    rw [hy, card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
    rw [spread, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    change _ ≤ ((∑ i, y i ^ 2) + (a - 1) ^ 2 + (l - 1) ^ 2) / 7
    unfold b at h ⊢
    linarith only [h]
  have hmin : 0 ≤ l ∧ l < 0.16 := ⟨hx _, hl⟩
  refine ⟨?_, ?_, ?_, ?_, hv⟩
  · unfold b at hv
    linarith only [hv, hd, hmin.2, sq_nonneg (a + l - 0.42), sq_nonneg (a - l - 0.10)]
  · linarith only [hv, hd, sq_nonneg (b - 0.418), sq_nonneg (a - l)]
  · unfold b a
    linarith only [h₆, hmin.2]
  · refine lt_of_le_of_ne (ha (by decide : (4 : Fin 7) ≤ 5)) ?_
    intro he
    change x 5 = x 4 at he
    change x 6 < 0.16 at hl
    simp only [spread, Fin.sum_univ_seven] at hs hd
    linarith only [hs, hd, hl, h₆, he, sq_nonneg (x 0 - 1.445), sq_nonneg (x 1 - 1.445),
      sq_nonneg (x 2 - 1.445), sq_nonneg (x 3 - 1.445), sq_nonneg (x 4 - 0.53),
      sq_nonneg (x 5 - 0.53), sq_nonneg (x 6 - 0.16)]

end HarmonicMap
