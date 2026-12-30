module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.SixSphere.SelfSNOne
import HarmonicMap.SixSphere.SelfEvenNineColumn
import HarmonicMap.SixSphere.SelfEvenPriceOff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Degree-two cost of the mean in (RE10)

III.3C.4, `main.tex` lines 12600–12621. In (SN1) the raising
coefficient equals one at degree zero. The scalar term costs 72v
in every column, and the skew term vanishes in the last column.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Mean interaction costs for general input and for the weak target alone. -/
theorem self_even_mean_price (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (U : Fin 7 → 𝓛) (hU : ∀ r, U r ∈ sphericalHarmonic 6 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let cW : Fin 7 → ℝ := Fin.lastCases 0 fun i => -18 * δ i
    let A := selfREField e (Matrix.diagonal cW) (selfREArray δ) (112 / 9) U
    (∑ r, ‖(sphericalHarmonic 6 2).starProjection (A r)‖ ^ 2) ≤
      13.25 ^ 2 * v * selfOddMass U ∧
    ((∀ i : Fin 6, U i.castSucc = 0) →
      (∑ r, ‖(sphericalHarmonic 6 2).starProjection (A r)‖ ^ 2) ≤
        8.5 ^ 2 * v * selfOddMass U) := by
  intro ℓ v δ cW A
  change 0 ≤ v at hv
  let B : Fin 7 → ℝ := Fin.lastCases 0 fun i => 2 / 3 * (v / 6 + δ i ^ 2 / 7)
  have hb : ∀ i, B i ≤ 2 * v / 3 := (self_sn_columns hs hl hv').2
  have hd : ∑ i, δ i ^ 2 = 7 * v := (self_re_spread hs hl hv').2.1
  have hw : 2 / 63 * (∑ i, ∑ j, Matrix.diagonal cW i j ^ 2) = 72 * v := by
    rw [self_even_weight_diagonal, Fin.sum_univ_castSucc]
    simp only [cW, Fin.lastCases_castSucc, Fin.lastCases_last, mul_pow, ← mul_sum, hd]
    ring
  have h := self_sn_one e hs hl hv' (Matrix.diagonal cW) (112 / 9) U hU
  change (∑ r, ‖(sphericalHarmonic 6 2).starProjection (A r)‖ ^ 2) ≤
    63 * (↑(0 : ℕ) + 2) * (↑(0 : ℕ) + 2 - 1) /
      (2 * (2 * (↑(0 : ℕ) + 2) + 3) * (2 * (↑(0 : ℕ) + 2) + 5)) *
    ∑ i, (2 / 63 * (∑ p, ∑ q, Matrix.diagonal cW p q ^ 2) +
      (112 / 9) ^ 2 * B i) * ‖U i‖ ^ 2 at h
  rw [show (63 : ℝ) * (↑(0 : ℕ) + 2) * (↑(0 : ℕ) + 2 - 1) /
    (2 * (2 * (↑(0 : ℕ) + 2) + 3) * (2 * (↑(0 : ℕ) + 2) + 5)) = 1 by norm_num,
    one_mul, hw] at h
  constructor
  · refine h.trans ?_
    rw [selfOddMass, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith only [hb i, hv]
  · intro hz
    refine h.trans ?_
    rw [selfOddMass, mul_sum]
    refine sum_le_sum fun i _ => ?_
    induction i using Fin.lastCases with
    | last =>
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [show B (Fin.last 6) = 0 by simp only [B, Fin.lastCases_last]]
      linarith only [hv]
    | cast i => simp [hz i]

end HarmonicMap
