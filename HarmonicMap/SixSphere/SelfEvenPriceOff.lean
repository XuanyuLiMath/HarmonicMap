module

public import HarmonicMap.Defs.SelfEvenPrice
public import Mathlib.Analysis.Real.Sqrt
import HarmonicMap.SixSphere.SelfEvenTenDeviation
import HarmonicMap.SixSphere.SelfEvenTenOff
import HarmonicMap.SixSphere.SelfEvenWeight
import HarmonicMap.SixSphere.SelfRESpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Off-diagonal prices on the first six axes

III.3C.4, `main.tex` lines 12655–12698. The negative product
coefficient in (3C.2) lets us discard a square of the pair sum.
The mean square of two distinct deviations then controls the cost.
-/

open Finset

public section

namespace HarmonicMap

/-- The matrix norm used in the projection cost reduces to the diagonal sum. -/
theorem self_even_price_diagonal_sum (W : Fin 7 → ℝ) :
    (∑ i, ∑ j, Matrix.diagonal W i j ^ 2) = ∑ i, W i ^ 2 := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ hj.symm, zero_pow (by decide)]
  · simp

private theorem even_price_off_cost (d q : ℝ) {a b m : ℝ}
    (hab : (a ^ 2 + b ^ 2) / 2 ≤ 7 / 2 * m ^ 2) :
    (16 / 143 - 8 / 121) * (((-d / 6 - q * a) ^ 2 + (-d / 6 - q * b) ^ 2) / 2) +
      (8 / 143 - 8 / 121) * (-d / 6 - q * a) * (-d / 6 - q * b) ≤
    (24 / 143 - 16 / 121) * (d ^ 2 / 36 + d * q / 3 * ((a + b) / 2)) +
      (8 / 143) * q ^ 2 * (7 / 2) * m ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_left hab (sq_nonneg q), sq_nonneg (q * (a + b))]

/-- The price of every distinct strong pair is bounded below by the chord in (RE10). -/
theorem self_even_price_off {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) {i j : Fin 6} (hij : i ≠ j) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let m := Real.sqrt v
    let K := 27.636 + 20.5 * m
    let S := ∑ k, W k ^ 2
    23.4 * (1 - m / 0.243) + 17.10 * (m / 0.243) ≤
      selfEvenPrice x (selfREWeight δ) W K S i.castSucc j.castSucc := by
  intro ℓ v δ J W m K S
  let d := J * (1 - ℓ) + 69 / 7
  let q := J + 18
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hm₂ : m ^ 2 = v := Real.sq_sqrt hv
  have hm' : m ≤ 0.243 := by
    change v < 0.059 at hv'
    nlinarith only [hm₂, hv']
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hδ, h₂, -⟩ := self_re_spread hs hl hv'
  change ∑ k, δ k ^ 2 = 7 * v at h₂
  rw [← hm₂] at h₂
  obtain ⟨hr, hab⟩ := self_even_ten_deviation_pair hm hδ h₂ hij
  obtain ⟨-, h₁, hd, hd', hq, hq', hw, -⟩ := self_even_weight hs hl₀ hl hv'
  have hS : S = 7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2 := by
    rw [hm₂]
    exact (self_even_price_diagonal_sum W).symm.trans hw
  change ∀ k : Fin 6, W k.castSucc = -d / 6 - q * δ k at h₁
  change 38.18 < d at hd
  change 49.47 < q at hq
  change 0 ≤ ℓ at hl₀
  change ℓ ≤ 0.10 at hl
  change -0.372 * (m / 0.243) ≤ (δ i + δ j) / 2 at hr
  have hd₁ : d ≤ 41.34 := by
    change d < 41.34 - 31.47 * ℓ at hd'
    linarith only [hd', hl₀]
  refine (self_even_ten_off hm hm' hl₀ hl hd.le hd₁ hq.le hq'.le hr).trans ?_
  rw [selfEvenPrice, ite_eq_right ((Fin.castSucc_injective 6).ne hij)]
  refine sub_le_sub (le_of_eq ?_) (div_le_div_of_nonneg_right ?_ hK)
  · simp only [selfREWeight, Fin.lastCases_castSucc, δ]
    ring
  · rw [hS, h₁, h₁, add_assoc, add_assoc]
    exact add_le_add le_rfl (even_price_off_cost d q hab)

end HarmonicMap
