module

public import HarmonicMap.Defs.SelfRE
public import HarmonicMap.SixSphere.SelfEASplit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diagonal coefficients for the fourth projection

III.3C.2, `main.tex` lines 12469–12533. The first six diagonal entries
are centered around minus one sixth of the last entry. Their centered
sum of squares gives the exact matrix norm used in (3C.2).
-/

open Finset

public section

namespace HarmonicMap

private theorem even_weight_square {W : Fin 7 → ℝ} {δ : Fin 6 → ℝ} {v d q : ℝ}
    (h₀ : W (Fin.last 6) = d) (h₁ : ∀ i : Fin 6, W i.castSucc = -d / 6 - q * δ i)
    (hs : ∑ i, δ i = 0) (hv : ∑ i, δ i ^ 2 = 7 * v) :
    (∑ i, ∑ j, Matrix.diagonal W i j ^ 2) = 7 * d ^ 2 / 6 + 7 * v * q ^ 2 := by
  have hrow (i) : (∑ j, Matrix.diagonal W i j ^ 2) = W i ^ 2 := by
    rw [sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq]
    · intro j _ hj
      rw [Matrix.diagonal_apply_ne _ hj.symm, zero_pow (by decide)]
    · simp
  have he (i : Fin 6) : W i.castSucc ^ 2 = d ^ 2 / 36 + d * q / 3 * δ i + q ^ 2 * δ i ^ 2 := by
    rw [h₁]
    ring
  simp only [hrow]
  rw [Fin.sum_univ_castSucc, h₀]
  simp only [he, sum_add_distrib, ← mul_sum, hs, hv, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The entries and squared norm of the diagonal part of the full 2,4 multiplier. -/
theorem self_even_weight {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let d := J * (1 - ℓ) + 69 / 7
    let q := J + 18
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    W (Fin.last 6) = d ∧ (∀ i : Fin 6, W i.castSucc = -d / 6 - q * δ i) ∧
      38.18 < d ∧ d < 41.34 - 31.47 * ℓ ∧ 49.47 < q ∧ q < 49.48 ∧
      (∑ i, ∑ j, Matrix.diagonal W i j ^ 2) = 7 * d ^ 2 / 6 + 7 * v * q ^ 2 ∧
      (∑ i, ∑ j, Matrix.diagonal W i j ^ 2) ≤ 3008 := by
  intro ℓ v δ J d q W
  have h₀ : W (Fin.last 6) = d := by
    simp only [W, selfREWeight, Fin.lastCases_last, d, ℓ]
    ring
  have h₁ (i : Fin 6) : W i.castSucc = -d / 6 - q * δ i := by
    simp only [W, selfREWeight, Fin.lastCases_castSucc, d, q, δ]
    ring
  have hδ : ∑ i, δ i = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    simp only [δ, ℓ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hs]
  have hv : ∑ i, δ i ^ 2 = 7 * v := (self_ea_split hs (by linarith only [hl])).1
  have hD := even_weight_square h₀ h₁ hδ hv
  change 0 ≤ ℓ at hl₀
  change ℓ ≤ 0.10 at hl
  change v < 0.059 at hv'
  have hd : 38.18 < d := by unfold d J; linarith only [hl]
  have hd' : d < 41.34 - 31.47 * ℓ := by unfold d J; linarith only [hl₀]
  have hq : 49.47 < q := by unfold q J; norm_num
  have hq' : q < 49.48 := by unfold q J; norm_num
  refine ⟨h₀, h₁, hd, hd', hq, hq', hD, ?_⟩
  rw [hD]
  have hd₂ : d ^ 2 ≤ 41.34 ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hd]) (by linarith only [hd', hl₀]) 2
  have hq₂ : q ^ 2 ≤ 49.48 ^ 2 :=
    pow_le_pow_left₀ (le_trans (by norm_num : (0 : ℝ) ≤ 49.47) hq.le) hq'.le 2
  linarith only [hd₂, hq₂, mul_le_mul_of_nonneg_right hv'.le (sq_nonneg q)]

end HarmonicMap
