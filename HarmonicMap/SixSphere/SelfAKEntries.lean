module

public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.SixSphere.SelfAKEven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the symmetric and skew entries

III.5A.2–3 of `main.tex`. Average the contributions of the two ordered
entries of each off-diagonal pair before applying its cost bound.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Right multiplication by the diagonal multiplier weights the columns. -/
theorem self_ak_columns (m : Fin 6 → ℝ) (A B : 𝕄) :
    (A * diagonal m * Bᵀ).trace = ∑ i, ∑ j, A i j * m j * B i j := by
  simp only [self_ak_pair, mul_diagonal]

/-- The diagonal of a skew matrix is zero. -/
theorem self_ak_skew_diag (N : 𝕄) (hn : Nᵀ = -N) (i : Fin 6) : N i i = 0 := by
  have h : N i i = -N i i := congrArg (fun A : 𝕄 => A i i) hn
  linarith only [h]

/-- A bound for all pairs gives the corresponding Frobenius estimate. -/
theorem self_ak_entries (m : Fin 6 → ℝ) (S N : 𝕄) (hs : Sᵀ = S)
    (hz : ∀ i, S i i = 0) (hn : Nᵀ = -N) (c d a b : ℝ)
    (h : ∀ i j : Fin 6, i ≠ j → ∀ u v : ℝ,
      -(a * u ^ 2 + b * v ^ 2) ≤ c * ((m i + m j) / 2) * u ^ 2 +
        2 * d * ((m j - m i) / 2) * u * v + (m i + m j) / 2 * v ^ 2) :
    -(a * ‖S‖ ^ 2 + b * ‖N‖ ^ 2) ≤ c * (S * diagonal m * Sᵀ).trace +
      2 * d * (N * diagonal m * Sᵀ).trace + (N * diagonal m * Nᵀ).trace := by
  let F := fun i j => a * S i j ^ 2 + b * N i j ^ 2 + c * (S i j * m j * S i j) +
    2 * d * (N i j * m j * S i j) + N i j * m j * N i j
  have he (i j : Fin 6) : 0 ≤ F i j + F j i := by
    by_cases hij : i = j
    · subst j
      simp only [F, hz, self_ak_skew_diag N hn]
      norm_num
    have hs' : S j i = S i j := congrArg (fun A : 𝕄 => A i j) hs
    have hn' : N j i = -N i j := congrArg (fun A : 𝕄 => A i j) hn
    unfold F
    rw [hs', hn']
    linarith only [h i j hij (S i j) (N i j)]
  have ht : 0 ≤ ∑ i, ∑ j, (F i j + F j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => he i j
  simp only [sum_add_distrib] at ht
  rw [sum_comm (f := fun i j => F j i)] at ht
  have hp : 0 ≤ ∑ i, ∑ j, F i j := by linarith only [ht]
  simp only [F, sum_add_distrib, ← mul_sum] at hp
  rw [self_ak_frobenius, self_ak_frobenius, self_ak_columns, self_ak_columns, self_ak_columns]
  linarith only [hp]

/-- The total off-diagonal cost in (AK1). -/
theorem self_ak_entries_odd {m : Fin 6 → ℝ} {K t : ℝ}
    (ht : ∑ i, m i = 0) (hn : ∑ i, m i ^ 2 = 1.5 * K ^ 2)
    (hk : 0 ≤ K) (hk' : K ≤ 7.114) (ht₀ : 0 ≤ t) (ht' : t ≤ 26.775)
    (S N : 𝕄) (hS : Sᵀ = S) (hz : ∀ i, S i i = 0) (hN : Nᵀ = -N) :
    -(1.215 * K * ‖S‖ ^ 2 + 7.51 * ‖N‖ ^ 2) ≤
      (1 + 0.3 * t / 155) * (S * diagonal m * Sᵀ).trace +
      2 * (1 - 0.25 * t / 155) * (N * diagonal m * Sᵀ).trace + (N * diagonal m * Nᵀ).trace :=
  self_ak_entries m S N hS hz hN _ _ _ _ fun _ _ hij =>
    self_ak_eigen ht hn hk hk' ht₀ ht' hij

/-- The total off-diagonal cost in (AK2). -/
theorem self_ak_entries_even {m : Fin 6 → ℝ} {K p t : ℝ}
    (ht : ∑ i, m i = 0) (hn : ∑ i, m i ^ 2 = 1.5 * K ^ 2)
    (hp : 0 ≤ p) (hk : 0 ≤ K) (hk' : K ≤ 7.114 * p) (ht₀ : 0 ≤ t) (ht' : t ≤ 26.775)
    (S N : 𝕄) (hS : Sᵀ = S) (hz : ∀ i, S i i = 0) (hN : Nᵀ = -N) :
    -(8.582 * p * ‖S‖ ^ 2 + 8.24 * p * ‖N‖ ^ 2) ≤
      (1 + 0.002 * t) * (S * diagonal m * Sᵀ).trace +
      2 * (1 - t / 600) * (N * diagonal m * Sᵀ).trace + (N * diagonal m * Nᵀ).trace :=
  self_ak_entries m S N hS hz hN _ _ _ _ fun _ _ hij =>
    self_ak_eigen_even ht hn hp hk hk' ht₀ ht' hij

end HarmonicMap
