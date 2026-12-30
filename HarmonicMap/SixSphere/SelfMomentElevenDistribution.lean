module

public import HarmonicMap.SixSphere.SelfMomentElevenOff
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The norm of the diagonal and skew sources

III.3E.6, `main.tex` lines 13511–13539. Apply the same
finite estimate to the centered spread and to the centered
square of the first harmonic.
-/

open Finset

public section

namespace HarmonicMap

private theorem moment_eleven_differences (δ : Fin 6 → ℝ) (hδ : ∑ i, δ i = 0) (i : Fin 6) :
    ∑ r, (δ r - δ i) ^ 2 ≤ 6 * ∑ r, δ r ^ 2 := by
  have hi := (self_g_eight_moments hδ (v := (∑ r, δ r ^ 2) / 7) (by ring)).2.2 i
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hδ,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [hi]

/-- Joint contraction against the quadratic matrices, including the spherical factor. -/
theorem self_moment_eleven_distribution (E : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, E r i j = E r j i) (δ w z : Fin 6 → ℝ)
    (hδ : ∑ i, δ i = 0) {R : ℝ} (hr : 0 ≤ R)
    (hn : (∑ i, δ i ^ 2) * ((∑ i, w i ^ 2) + 3 * (∑ i, z i ^ 2)) ≤ 63 / 2 * R ^ 2) :
    |1 / Real.sqrt (63 / 2) * ∑ r, ∑ i,
      (δ i * w r * E r i i + (δ r - δ i) * z i * E r i r)| ≤
      R * Real.sqrt (∑ r, ∑ i, ∑ j, E r i j ^ 2) := by
  let D := fun r i => δ i * w r
  let L := fun r i => (δ r - δ i) * z i
  have hd : (∑ r, ∑ i, D r i ^ 2) = (∑ i, δ i ^ 2) * (∑ i, w i ^ 2) := by
    simp only [D, mul_pow, ← sum_mul, ← mul_sum]
  have hl : (∑ r, ∑ i, L r i ^ 2) ≤ 6 * (∑ i, δ i ^ 2) * ∑ i, z i ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [L, mul_pow, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (moment_eleven_differences δ hδ i) (sq_nonneg _)
  have hs₀ : 0 < Real.sqrt (63 / 2) := by positivity
  have hnorm : (∑ r, ∑ i, D r i ^ 2) + 1 / 2 * (∑ r, ∑ i, L r i ^ 2) ≤
      (Real.sqrt (63 / 2) * R) ^ 2 := by
    rw [hd, mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hl, hn]
  have h := self_moment_eleven_off E hs D L
    (fun r => by simp only [L, sub_self, zero_mul]) (mul_nonneg hs₀.le hr) hnorm
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (63 / 2)), one_div,
    inv_mul_le_iff₀ hs₀, ← mul_assoc]
  exact h

end HarmonicMap
