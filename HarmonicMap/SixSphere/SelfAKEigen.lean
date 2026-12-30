module

public import HarmonicMap.SixSphere.SelfAKOff
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The strong symmetric and skew pairs

III.5A.2 of `main.tex`. Use the other four eigenvalues in the trace identity
to control the half-difference, then apply the two-variable estimate.
-/

open Finset

public section

namespace HarmonicMap

/-- The joint bound for the two half-sums in an off-diagonal pair. -/
theorem self_ak_eigen_pair {m : Fin 6 → ℝ} {K : ℝ}
    (ht : ∑ i, m i = 0) (hn : ∑ i, m i ^ 2 = 1.5 * K ^ 2)
    {i j : Fin 6} (hij : i ≠ j) :
    ((m j - m i) / 2) ^ 2 ≤ 0.75 * K ^ 2 - 1.5 * ((m i + m j) / 2) ^ 2 := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have hc := sq_sum_le_card_mul_sum_sq (s := (univ.erase i).erase j) (f := m)
  rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), ht,
    sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), hn] at hc
  norm_num at hc
  linarith only [hc]

/-- Off-diagonal part of (AK1) for the two normalized entries. -/
theorem self_ak_eigen {m : Fin 6 → ℝ} {K t : ℝ}
    (ht : ∑ i, m i = 0) (hn : ∑ i, m i ^ 2 = 1.5 * K ^ 2)
    (hk : 0 ≤ K) (hk' : K ≤ 7.114) (ht₀ : 0 ≤ t) (ht' : t ≤ 26.775)
    {i j : Fin 6} (hij : i ≠ j) (S N : ℝ) :
    let A := (m i + m j) / 2
    let B := (m j - m i) / 2
    (-(1.215 * K * S ^ 2 + 7.51 * N ^ 2) ≤
      (1 + 0.3 * t / 155) * A * S ^ 2 + 2 * (1 - 0.25 * t / 155) * B * S * N + A * N ^ 2) := by
  intro A B
  have h := self_ak_eigen_pair ht hn hij
  have he : (1 - 0.25 * t / 155) ^ 2 ≤ 1 := by
    nlinarith only [ht₀, ht']
  have hb : (-((1 - 0.25 * t / 155) * B)) ^ 2 ≤ 0.75 * K ^ 2 - 1.5 * |A| ^ 2 := by
    rw [sq_abs, neg_sq, mul_pow]
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg B)).trans (by rwa [one_mul])
  have h₁ : 0 ≤ 1.052 * |A| + (1 + 0.3 * t / 155) * A := by
    have hd : 1 + 0.3 * t / 155 ≤ 1.052 := by linarith only [ht']
    linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg A),
      mul_le_mul_of_nonneg_left (neg_le_abs A) (by positivity : 0 ≤ 1 + 0.3 * t / 155)]
  linarith only [self_ak_off hk hk' (abs_nonneg A) hb S N, mul_nonneg h₁ (sq_nonneg S),
    mul_le_mul_of_nonneg_right (neg_le_abs A) (sq_nonneg N)]

end HarmonicMap
