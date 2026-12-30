module

public import HarmonicMap.SixSphere.SelfEvenWeight
public import HarmonicMap.SixSphere.SelfSNOne
import HarmonicMap.SixSphere.SelfEvenMonotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniform bound for the remaining fourth projection

III.3C.2, `main.tex` lines 12469–12533. Apply (SN1) with the diagonal
of the full degree-two to degree-four multiplier in (3C.1).
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The squared norm of the fourth projection is bounded by 293 times the input mass. -/
theorem self_even_bound (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl₀ : 0 ≤ x (Fin.last 6))
    (hl : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (V : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 2) :
    let ℓ := x (Fin.last 6)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let h := (16 : ℝ) * (2 * 2 + 7) / 9
    (∑ r, ‖(sphericalHarmonic 6 4).starProjection
        (selfREField e (Matrix.diagonal W) (selfREArray δ) h V r)‖ ^ 2) ≤
      293 * ∑ i, ‖V i‖ ^ 2 := by
  intro ℓ δ J W h
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let D := Matrix.diagonal W
  let B : Fin 7 → ℝ := Fin.lastCases 0 fun i => 2 / 3 * (v / 6 + δ i ^ 2 / 7)
  let Γ₂ := (63 : ℝ) * 4 * (4 - 1) / (2 * (2 * 4 + 3) * (2 * 4 + 5))
  have hb : ∀ i, B i ≤ 2 * v / 3 := (self_sn_columns hs hl hv').2
  have hd : (∑ i, ∑ j, D i j ^ 2) ≤ 3008 := (self_even_weight hs hl₀ hl hv').2.2.2.2.2.2.2
  have hv : v ≤ 0.059049 := by
    change v < 0.059 at hv'
    linarith only [hv']
  have hΓ : Γ₂ * (2 / 63 * (∑ i, ∑ j, D i j ^ 2) + h ^ 2 * (2 * v / 3)) ≤ 293 :=
    self_even_gamma hv hd
  have ha : (∑ r, ‖(sphericalHarmonic 6 4).starProjection
      (selfREField e D (selfREArray δ) h V r)‖ ^ 2) ≤
      Γ₂ * ∑ i, (2 / 63 * (∑ p, ∑ q, D p q ^ 2) + h ^ 2 * B i) * ‖V i‖ ^ 2 := by
    let k := (↑(2 : ℕ) : ℝ) + 2
    rw [show Γ₂ = 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
      by norm_num [k, Γ₂]]
    exact self_sn_one e hs hl hv' D h V hV
  refine ha.trans ?_
  rw [mul_sum _ _ Γ₂, mul_sum _ _ (293 : ℝ)]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc Γ₂]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hΓ) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _))) (by norm_num [Γ₂])

end HarmonicMap
