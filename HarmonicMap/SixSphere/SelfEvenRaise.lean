module

public import HarmonicMap.SixSphere.SelfOddPair
public import HarmonicMap.SixSphere.SelfSNOne
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The degree-four to degree-six pairing

III.3C.1, `main.tex` lines 12456–12463, in the proof of (RE8).
Apply (SN1) to the full multiplier, using the squared norm of the
diagonal array and the uniform skew column bound.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_raise_diagonal {δ : Fin 6 → ℝ} {v : ℝ}
    (hδ : ∑ i, δ i = 0) (hv : ∑ i, δ i ^ 2 = 7 * v) :
    2 / 63 * (∑ i, ∑ j, Matrix.diagonal (selfREWeight δ) i j ^ 2) =
      4 * 11.5 ^ 2 / 147 + 72 * v := by
  simp only [Matrix.diagonal_apply, ite_pow, zero_pow (by decide : 2 ≠ 0),
    sum_ite_eq, mem_univ, ite_true]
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

/-- The squared cost of the (RE1) pairing in degrees four and six of (RE8). -/
theorem self_even_raise (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (V W : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 4)
    (hW : ∀ i, W i ∈ sphericalHarmonic 6 6) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let h := (16 : ℝ) * (2 * 4 + 7) / 9
    (∑ r, ⟪selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) h V r, W r⟫) ^ 2 ≤
      3.706 * (3.60 + 547 * v) * (∑ i, ‖V i‖ ^ 2) * ∑ i, ‖W i‖ ^ 2 := by
  intro ℓ v δ h
  let D := Matrix.diagonal (selfREWeight δ)
  let B : Fin 7 → ℝ := Fin.lastCases 0 fun i => 2 / 3 * (v / 6 + δ i ^ 2 / 7)
  obtain ⟨hδ, hδ₂, -⟩ := self_re_spread hs hl hv'
  have hv : 0 ≤ v := by
    have hn : 0 ≤ ∑ i, δ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    change (∑ i, δ i ^ 2) = 7 * v at hδ₂
    linarith only [hn, hδ₂]
  have hb : ∀ i, B i ≤ 2 * v / 3 := (self_sn_columns hs hl hv').2
  have hd : 2 / 63 * (∑ p, ∑ q, D p q ^ 2) = 4 * 11.5 ^ 2 / 147 + 72 * v :=
    even_raise_diagonal hδ hδ₂
  have ha : (∑ r, ‖(sphericalHarmonic 6 6).starProjection
      (selfREField e D (selfREArray δ) h V r)‖ ^ 2) ≤
      1890 / 510 * ∑ i, (2 / 63 * (∑ p, ∑ q, D p q ^ 2) + h ^ 2 * B i) * ‖V i‖ ^ 2 := by
    let k := (↑(4 : ℕ) : ℝ) + 2
    rw [show (1890 / 510 : ℝ) = 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
      by norm_num [k]]
    exact self_sn_one e hs hl hv' D h V hV
  refine (self_odd_pair_sq 6 _ W hW).trans (mul_le_mul_of_nonneg_right
    (ha.trans ?_) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [hd, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc (1890 / 510 : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold h
  linarith only [hb i, hv]

end HarmonicMap
