module

public import HarmonicMap.SixSphere.SelfSNOne
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Cubic input coefficients in the raising estimate

III.3B.3, `main.tex` lines 12261–12293. Keep the diagonal weight of
each strong target separately before taking the two different costs.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_strong_diagonal {δ : Fin 6 → ℝ} {v : ℝ}
    (hδ : ∑ i, δ i = 0) (hv : ∑ i, δ i ^ 2 = 7 * v) :
    let D := Matrix.diagonal (selfREWeight δ)
    2 / 63 * (∑ i, ∑ j, D i j ^ 2) = 4 * 11.5 ^ 2 / 147 + 72 * v := by
  intro D
  have hw (i) : ∑ j, D i j ^ 2 = selfREWeight δ i ^ 2 := by
    rw [sum_eq_single i]
    · simp only [D, Matrix.diagonal_apply_eq]
    · intro j _ hj
      simp only [D, Matrix.diagonal_apply_ne _ (Ne.symm hj), zero_pow (by decide : 2 ≠ 0)]
    · simp
  simp_rw [hw]
  rw [Fin.sum_univ_castSucc]
  have h (i : Fin 6) : selfREWeight δ i.castSucc ^ 2 =
      (11.5 / 7) ^ 2 + 2 * (11.5 / 7) * 18 * δ i + 18 ^ 2 * δ i ^ 2 := by
    simp only [selfREWeight, Fin.lastCases_castSucc]
    ring
  simp only [h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, hδ, hv]
  simp only [selfREWeight, Fin.lastCases_last]
  push_cast
  ring

/-- The squared norm estimate (SN1) with its exact row coefficients. -/
theorem self_odd_strong_raise (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 3) (hz : V (Fin.last 6) = 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let G := 63 * 5 * 4 / (2 * 13 * 15 : ℝ)
    let h := 16 * 13 / (9 : ℝ)
    let K := fun i => G * (4 * 11.5 ^ 2 / 147 + 72 * v +
      2 / 3 * h ^ 2 * (v / 6 + δ i ^ 2 / 7))
    let F := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (16 * 13 / 9)
    (∑ r, ‖(sphericalHarmonic 6 5).starProjection (F V r)‖ ^ 2) ≤
      ∑ i : Fin 6, K i * ‖V i.castSucc‖ ^ 2 := by
  intro ℓ v δ G h K F
  obtain ⟨hδ, hδ₂, -⟩ := self_re_spread hs hl hv'
  let D := Matrix.diagonal (selfREWeight δ)
  let B : Fin 7 → ℝ := Fin.lastCases 0 fun i => 2 / 3 * (v / 6 + δ i ^ 2 / 7)
  have ha : (∑ r, ‖(sphericalHarmonic 6 5).starProjection (F V r)‖ ^ 2) ≤
      G * ∑ i, (2 / 63 * (∑ p, ∑ q, D p q ^ 2) + h ^ 2 * B i) * ‖V i‖ ^ 2 := by
    let k := (↑(3 : ℕ) : ℝ) + 2
    have hG : G = 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5)) := by
      norm_num [G, k]
    rw [hG]
    exact self_sn_one e hs hl hv' D h V hV
  have hd : 2 / 63 * (∑ p, ∑ q, D p q ^ 2) = 4 * 11.5 ^ 2 / 147 + 72 * v :=
    odd_strong_diagonal hδ hδ₂
  apply ha.trans_eq
  rw [hd, Fin.sum_univ_castSucc (n := 6), hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [K, B, Fin.lastCases_castSucc]
  ring

end HarmonicMap
