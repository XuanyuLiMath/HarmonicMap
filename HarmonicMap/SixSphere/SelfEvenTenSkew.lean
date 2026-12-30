module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.SixSphere.SelfSNOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Skew raising from the constant and quadratic degrees

III.3C.4, `main.tex` lines 12709–12763. Use the skew multiplier alone
in (SN1) and bound each input column by two thirds of the spread v.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_ten_skew_aux (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {j : ℕ} (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 j) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let L := selfRESkew e (selfREArray δ) V
    let k := (j : ℝ) + 2
    let Γ₂ := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
    (∑ r, ‖(sphericalHarmonic 6 (j + 2)).starProjection (L r)‖ ^ 2) ≤
      Γ₂ * (2 * v / 3) * selfOddMass V := by
  intro ℓ v δ L k Γ₂
  let B : Fin 7 → ℝ := Fin.lastCases 0 fun i => 2 / 3 * (v / 6 + δ i ^ 2 / 7)
  have hb : ∀ i, B i ≤ 2 * v / 3 := (self_sn_columns hs hl hv').2
  have hΓ : 0 ≤ Γ₂ := by
    have hk : 0 ≤ k - 1 := by unfold k; linarith only [Nat.cast_nonneg (α := ℝ) j]
    have hk' : 0 ≤ k := by unfold k; positivity
    unfold Γ₂
    positivity
  have he (r) : selfREField e 0 (selfREArray δ) (-1) V r = L r := by
    simp only [selfREField, Pi.zero_apply, zero_smul, sum_const_zero, neg_one_smul,
      zero_sub, neg_neg, L]
  have h := self_sn_one e hs hl hv' 0 (-1) V hV
  change (∑ r, ‖(sphericalHarmonic 6 (j + 2)).starProjection
      (selfREField e 0 (selfREArray δ) (-1) V r)‖ ^ 2) ≤
    Γ₂ * ∑ i, (2 / 63 * (∑ _p : Fin 7, ∑ _q : Fin 7, (0 : ℝ) ^ 2) +
      (-1) ^ 2 * B i) * ‖V i‖ ^ 2 at h
  simp only [he, zero_pow (by decide : 2 ≠ 0), sum_const_zero, mul_zero, zero_add,
    neg_sq, one_pow, one_mul] at h
  refine h.trans ?_
  rw [mul_assoc Γ₂]
  refine mul_le_mul_of_nonneg_left ?_ hΓ
  unfold selfOddMass
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

/-- The skew square on a quadratic input is at most 1.764 times v times its mass. -/
theorem self_even_ten_skew (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 2) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let L := selfRESkew e (selfREArray δ) V
    (∑ r, ‖(sphericalHarmonic 6 4).starProjection (L r)‖ ^ 2) ≤
      1.764 * v * selfOddMass V := by
  intro ℓ v δ L
  refine (even_ten_skew_aux e hs hl hv' V hV).trans
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  change 0 ≤ v at hv
  change 63 * (↑(2 : ℕ) + 2) * (↑(2 : ℕ) + 2 - 1) /
    (2 * (2 * (↑(2 : ℕ) + 2) + 3) * (2 * (↑(2 : ℕ) + 2) + 5)) * (2 * v / 3) ≤ 1.764 * v
  push_cast
  linarith only [hv]

/-- The skew square on a constant input is at most two thirds of v times its mass. -/
theorem self_even_ten_skew_zero (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (_hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let L := selfRESkew e (selfREArray δ) V
    (∑ r, ‖(sphericalHarmonic 6 2).starProjection (L r)‖ ^ 2) ≤
      2 * v / 3 * selfOddMass V := by
  intro ℓ v δ L
  refine (even_ten_skew_aux e hs hl hv' V hV).trans_eq ?_
  rw [show (63 : ℝ) * (↑(0 : ℕ) + 2) * (↑(0 : ℕ) + 2 - 1) /
    (2 * (2 * (↑(0 : ℕ) + 2) + 3) * (2 * (↑(0 : ℕ) + 2) + 5)) = 1 by norm_num, one_mul]

end HarmonicMap
