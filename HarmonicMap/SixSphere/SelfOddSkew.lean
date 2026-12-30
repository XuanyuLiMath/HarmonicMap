module

public import HarmonicMap.SixSphere.SelfOddPair
public import HarmonicMap.SixSphere.SelfSNOne
import Mathlib.Tactic.Positivity

/-!
# The skew cost on a pair of degrees

III.3B.1–3, `main.tex` lines 12192–12284. Apply (SN1) to the
skew multiplier alone and bound every column by 2v/3.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The projected skew cost, including its sign in the combined field. -/
theorem self_odd_skew_sq (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {j : ℕ} (h : ℝ) (V W : Fin 7 → 𝓛) (hV : ∀ i, V i ∈ sphericalHarmonic 6 j)
    (hW : ∀ i, W i ∈ sphericalHarmonic 6 (j + 2)) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let k := (j : ℝ) + 2
    let Γ₂ := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
    (∑ r, ⟪selfREField e 0 (selfREArray δ) h V r, W r⟫) ^ 2 ≤
      Γ₂ * (h ^ 2 * (2 * v / 3)) * (∑ i, ‖V i‖ ^ 2) * ∑ i, ‖W i‖ ^ 2 := by
  intro ℓ v δ k Γ₂
  let B : Fin 7 → ℝ := Fin.lastCases 0 fun i => 2 / 3 * (v / 6 + δ i ^ 2 / 7)
  have hb : ∀ i, B i ≤ 2 * v / 3 := (self_sn_columns hs hl hv').2
  have hΓ : 0 ≤ Γ₂ := by
    have hk : 0 ≤ k - 1 := by unfold k; linarith only [Nat.cast_nonneg (α := ℝ) j]
    unfold Γ₂
    have hk' : 0 ≤ k := by unfold k; positivity
    positivity
  refine (self_odd_pair_sq (j + 2) _ W hW).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  refine (self_sn_one e hs hl hv' 0 h V hV).trans ?_
  rw [mul_assoc Γ₂]
  refine mul_le_mul_of_nonneg_left ?_ hΓ
  rw [mul_sum _ _ (h ^ 2 * (2 * v / 3))]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖V i‖)
  simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), sum_const_zero, mul_zero, zero_add]
  exact mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)

end HarmonicMap
