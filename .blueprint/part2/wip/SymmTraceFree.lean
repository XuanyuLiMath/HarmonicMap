module

public import HarmonicMap.LinearAlgebra.TangentialMatrix
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Fin

/-!
# A Cauchy–Schwarz estimate for weighted sums of a symmetric trace-free matrix

`main.tex` lines 2960–2996 (the matrix inequality behind the lower bound `θ ≥ 1 - 5√(d/6)`). For a
weight vector `c` with `∑ c_i = 0` and a symmetric matrix `G` with zero trace, the weighted Hilbert
norm `∑ c_i ∑_k G_{ik}²` is controlled by `κ ∑_{i,k} G_{ik}²` as soon as `25 ∑ c_i² ≤ 42 κ²`. The
core is the Cauchy–Schwarz inequality for the two trace-free matrices
`a_{ik} = δ_{ik} c_i - (c_i + c_k)/7` and `b_{ik} = t_i t_k - δ_{ik} S/6 + S/42`, with `S = ∑ t_i²`.
-/

@[expose] public section

namespace HarmonicMap

set_option maxRecDepth 4000 in
/-- For `∑ c_i = 0` and `∑ t_i = 0`:
`42 (∑ c_i t_i²)² ≤ 25 (∑ c_i²) (∑ t_i²)²`. The Cauchy–Schwarz inequality `42 κ² = 25 ∑ c²`
is sharp at `c = t = (6, -1, …, -1)`. -/
theorem sq_sum_mul_sq_le_of_sum_zero {c t : Fin 7 → ℝ} (hc : ∑ i, c i = 0) (ht : ∑ i, t i = 0) :
    42 * (∑ i, c i * t i ^ 2) ^ 2 ≤ 25 * (∑ i, c i ^ 2) * (∑ i, t i ^ 2) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, t i ^ 2 := ⟨_, rfl⟩
  have hS' := hS
  simp only [Fin.sum_univ_seven] at hS'
  obtain ⟨a, ha⟩ : ∃ a : Fin 7 → Fin 7 → ℝ,
      a = fun i k => (if i = k then c i else 0) - (c i + c k) / 7 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 7 → Fin 7 → ℝ,
      b = fun i k => t i * t k - (if i = k then S / 6 else 0) + S / 42 := ⟨_, rfl⟩
  have cs := double_cauchy_schwarz a b
  simp only [Fin.sum_univ_seven] at hc ht
  have e1 : (∑ p, ∑ q, a p q * b p q) = ∑ i, c i * t i ^ 2 := by
    simp only [ha, hb, Fin.sum_univ_seven, Fin.reduceEq, ite_true, ite_false]
    linear_combination
      (-(S / 7)) * hc + (-(2 / 7) * (c 0 * t 0 + c 1 * t 1 + c 2 * t 2 + c 3 * t 3 + c 4 * t 4
        + c 5 * t 5 + c 6 * t 6)) * ht
  have e2 : (∑ p, ∑ q, a p q ^ 2) = 5 / 7 * ∑ i, c i ^ 2 := by
    simp only [ha, Fin.sum_univ_seven, Fin.reduceEq, ite_true, ite_false]
    linear_combination (2 / 49 * (c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + c 6)) * hc
  have e3 : (∑ p, ∑ q, b p q ^ 2) = 5 / 6 * S ^ 2 := by
    simp only [hb, Fin.sum_univ_seven, Fin.reduceEq, ite_true, ite_false]
    linear_combination
      (-((t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 + t 3 ^ 2 + t 4 ^ 2 + t 5 ^ 2 + t 6 ^ 2) + 2 / 3 * S)) * hS'
      + (S / 21 * (t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6)) * ht
  rw [e1, e2, e3] at cs
  rw [← hS]
  nlinarith [cs]

/-- For a symmetric trace-free matrix `G` and a weight vector `c` with `∑ c_i = 0`, the weighted
sum of squared rows is bounded by `κ` times the total provided `25 ∑ c_i² ≤ 42 κ²` and `0 ≤ κ`.
This is the step that turns the Cauchy–Schwarz estimate into `θ ≥ 1 - 5 √(d/6)`. -/
theorem sum_weight_mul_sq_le {c : Fin 7 → ℝ} {G : Fin 7 → Fin 7 → ℝ} (hc : ∑ i, c i = 0)
    (hG : ∀ i k, G i k = G k i) (htr : ∑ i, G i i = 0) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : 25 * ∑ i, c i ^ 2 ≤ 42 * κ ^ 2) :
    ∑ i, c i * ∑ k, G i k ^ 2 ≤ κ * ∑ i, ∑ k, G i k ^ 2 := by
  have hS0 : (0 : ℝ) ≤ ∑ i, G i i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- diagonal: `∑ c_i G_ii² ≤ κ ∑ G_ii²` by the Cauchy–Schwarz estimate above
  have hdiag : ∑ i, c i * G i i ^ 2 ≤ κ * ∑ i, G i i ^ 2 := by
    have hm1 := sq_sum_mul_sq_le_of_sum_zero (c := c) (t := fun i => G i i) hc htr
    have hsq : (∑ i, c i * G i i ^ 2) ^ 2 ≤ (κ * ∑ i, G i i ^ 2) ^ 2 := by
      nlinarith [hm1, mul_le_mul_of_nonneg_right h (sq_nonneg (∑ i, G i i ^ 2))]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hκ hS0)).2
  -- off-diagonal: `c_i + c_k ≤ 2 κ` for `i ≠ k`
  have hoff : ∀ i k, i ≠ k → c i + c k ≤ 2 * κ := by
    intro i k hik
    have hpair : c i ^ 2 + c k ^ 2 ≤ ∑ j, c j ^ 2 := by
      have e : c i ^ 2 + c k ^ 2 = ∑ j ∈ ({i, k} : Finset (Fin 7)), c j ^ 2 :=
        (Finset.sum_pair (f := fun j => c j ^ 2) hik).symm
      rw [e]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg _
    have hsq2 : (c i + c k) ^ 2 ≤ (2 * κ) ^ 2 := by
      nlinarith [hpair, h, sq_nonneg (c i - c k)]
    exact (abs_le_of_sq_le_sq' hsq2 (by positivity)).2
  -- the roles of `c_i` and `c_k` are symmetric in the double sum
  have hswap : (∑ i, ∑ k, c i * G i k ^ 2) = ∑ i, ∑ k, c k * G i k ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hG y x]
  -- the slack `∑∑ (2κ - c_i - c_k) G_{ik}²` is nonnegative
  have hslack : (0 : ℝ) ≤ ∑ i, ∑ k, (2 * κ - c i - c k) * G i k ^ 2 := by
    have hlow : (∑ i, ∑ k, (if i = k then (2 * κ - 2 * c i) * G i i ^ 2 else 0))
        ≤ ∑ i, ∑ k, (2 * κ - c i - c k) * G i k ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      split_ifs with hik
      · subst hik; apply le_of_eq; ring
      · exact mul_nonneg (by linarith [hoff i k hik]) (sq_nonneg _)
    have hdiagsum : (∑ i, ∑ k, (if i = k then (2 * κ - 2 * c i) * G i i ^ 2 else 0))
        = ∑ i, (2 * κ - 2 * c i) * G i i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [hdiagsum] at hlow
    have hd : ∑ i, (2 * κ - 2 * c i) * G i i ^ 2
        = 2 * (κ * ∑ i, G i i ^ 2) - 2 * ∑ i, c i * G i i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hd] at hlow
    linarith [hlow, hdiag]
  -- expand the slack into the three double sums
  have s1 : (∑ i, ∑ k, (2 * κ - c i - c k) * G i k ^ 2)
      = (∑ i, ∑ k, 2 * κ * G i k ^ 2) - (∑ i, ∑ k, c i * G i k ^ 2)
        - (∑ i, ∑ k, c k * G i k ^ 2) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have s2 : (∑ i, ∑ k, 2 * κ * G i k ^ 2) = 2 * (κ * ∑ i, ∑ k, G i k ^ 2) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have d1 : (∑ i, c i * ∑ k, G i k ^ 2) = ∑ i, ∑ k, c i * G i k ^ 2 := by
    simp only [Finset.mul_sum]
  rw [d1]
  linarith [hslack, s1, s2, hswap]

end HarmonicMap
