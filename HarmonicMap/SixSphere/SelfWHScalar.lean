module

public import HarmonicMap.SixSphere.SelfWHLow
public import HarmonicMap.SixSphere.SelfWHPenalty
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combining the scalar projection costs

III.4A.4, `main.tex` lines 13849–13933, (4A.3). Charge the
nonzonal remainder to the same degrees of the input, then use
the high odd projections for the low zonal completion.
-/

public section

namespace HarmonicMap

private theorem wh_start (sharp : Bool) {c : ℝ} (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) (w : Bool)
    (U V F Z : ℕ → ℝ) (m b : ℝ)
    (hF : ∀ j, F j ^ 2 ≤ U j) (h₀ : F 0 = m) (h₂ : F 2 ^ 2 = 3 / 16 * b ^ 2)
    (h₁ : Z 1 ^ 2 = (m + b / 2) ^ 2 / 7)
    (hz : ∀ j, Z j = selfZonalC j * F (j + 1) + selfZonalLower j * F (j - 1))
    (ho : 20 * (V 1 - Z 1 ^ 2) - 25 * (V 3 - Z 3 ^ 2) ≤
      1.5 * (U 2 - F 2 ^ 2 + (U 4 - F 4 ^ 2))) :
    let d : ℝ := if w then 26.25 else 0
    let k := if w then selfWHCharge sharp m b else 17 * (m + b / 5) ^ 2
    c * (20 * V 1 - 25 * V 3) + d * (Z 1 ^ 2 + Z 3 ^ 2) ≤
      7.5 * (U 0 + U 2 + U 4) + 32 * F 4 ^ 2 + k := by
  intro d k
  have hl := self_wh_low_with_charge sharp m b (F 2) (F 4) c h₂ hc hc' w
  change (20 * c + d) * (m + b / 2) ^ 2 / 7 -
    (25 * c - d) * (selfZonalC 2 * F 2 + selfZonalC 3 * F 4) ^ 2 ≤
      7.5 * (m ^ 2 + F 2 ^ 2 + F 4 ^ 2) + 32 * F 4 ^ 2 + k at hl
  have h₃ : Z 3 = selfZonalC 2 * F 2 + selfZonalC 3 * F 4 :=
    (hz 3).trans (add_comm _ _)
  rw [← h₃, mul_div_assoc, ← h₁] at hl
  have h0 := hF 0
  rw [h₀] at h0
  have hp := mul_le_mul_of_nonneg_left ho (by linarith : 0 ≤ c)
  have hq := mul_le_mul_of_nonneg_right (show 1.5 * c ≤ 7.5 by linarith)
    (add_nonneg (sub_nonneg.mpr (hF 2)) (sub_nonneg.mpr (hF 4)))
  linarith only [hp, hq, hl, h0]

/-- A single real target component of (4A.3), with its degree-four penalty retained. -/
theorem self_wh_scalar_with_charge (sharp : Bool)
    {c : ℝ} (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) (w : Bool)
    (U V F Z : ℕ → ℝ) (m b : ℝ)
    (hF : ∀ j, F j ^ 2 ≤ U j) (hZ : ∀ j, Z j ^ 2 ≤ V j)
    (h₀ : F 0 = m) (h₂ : F 2 ^ 2 = 3 / 16 * b ^ 2)
    (h₁ : Z 1 ^ 2 = (m + b / 2) ^ 2 / 7)
    (hz : ∀ j, Z j = selfZonalC j * F (j + 1) + selfZonalLower j * F (j - 1))
    (ho : 20 * (V 1 - Z 1 ^ 2) - 25 * (V 3 - Z 3 ^ 2) ≤
      1.5 * (U 2 - F 2 ^ 2 + (U 4 - F 4 ^ 2)))
    (hE : Summable (fun j => selfWRLambda j * U j))
    (hu : Summable U) (hv : Summable (fun i => (selfWRLambda (i + 3) - 14) * V (i + 3)))
    (hs : Summable (fun i => Z (2 * i + 1) ^ 2)) :
    let d : ℝ := if w then 26.25 else 0
    let k := if w then selfWHCharge sharp m b else 17 * (m + b / 5) ^ 2
    c * (20 * V 1 - 2.5 * ∑' i, (selfWRLambda (i + 3) - 14) * V (i + 3)) +
      d * (∑' i, Z (2 * i + 1) ^ 2) ≤ 7.5 * ((∑' j, U j) - U 1) +
        k - 55 * c * V 4 := by
  intro d k
  have hp := wh_start sharp hc hc' w U V F Z m b hF h₀ h₂ h₁ hz ho
  change c * (20 * V 1 - 25 * V 3) + d * (Z 1 ^ 2 + Z 3 ^ 2) ≤
    7.5 * (U 0 + U 2 + U 4) + 32 * F 4 ^ 2 + k at hp
  have hd : d ≤ 26.25 := by unfold d; split <;> norm_num
  have he (i : ℕ) : 2 * (i + 2) + 1 = 2 * i + 5 := by omega
  have hs' := (hasSum_nat_add_iff' 2).mpr hs.hasSum
  have hv' := (hasSum_nat_add_iff' 2).mpr hv.hasSum
  have hu' := (hasSum_nat_add_iff' 6).mpr hu.hasSum
  simp only [he, Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    mul_zero] at hs' hv' hu'
  have h := self_wh_penalty hc hd U V F Z hF hZ hz hE hu'.summable hv'.summable hs'.summable
  rw [hu'.tsum_eq, hv'.tsum_eq, hs'.tsum_eq] at h
  have h₃ : selfWRLambda 3 = 24 := by norm_num [selfWRLambda]
  have h₄ : selfWRLambda 4 = 36 := by norm_num [selfWRLambda]
  norm_num only [h₃, h₄, Nat.reduceAdd, Nat.reduceMul] at h
  have hu₀ (j : ℕ) := (sq_nonneg _).trans (hF j)
  linarith only [h, hp, hu₀ 3, hu₀ 5]

/-- A single real target component of (4A.3), with its degree-four penalty retained. -/
theorem self_wh_scalar {c : ℝ} (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) (w : Bool)
    (U V F Z : ℕ → ℝ) (m b : ℝ)
    (hF : ∀ j, F j ^ 2 ≤ U j) (hZ : ∀ j, Z j ^ 2 ≤ V j)
    (h₀ : F 0 = m) (h₂ : F 2 ^ 2 = 3 / 16 * b ^ 2)
    (h₁ : Z 1 ^ 2 = (m + b / 2) ^ 2 / 7)
    (hz : ∀ j, Z j = selfZonalC j * F (j + 1) + selfZonalLower j * F (j - 1))
    (ho : 20 * (V 1 - Z 1 ^ 2) - 25 * (V 3 - Z 3 ^ 2) ≤
      1.5 * (U 2 - F 2 ^ 2 + (U 4 - F 4 ^ 2)))
    (hE : Summable (fun j => selfWRLambda j * U j))
    (hu : Summable U) (hv : Summable (fun i => (selfWRLambda (i + 3) - 14) * V (i + 3)))
    (hs : Summable (fun i => Z (2 * i + 1) ^ 2)) :
    let d : ℝ := if w then 26.25 else 0
    let k : ℝ := if w then 29 else 17
    c * (20 * V 1 - 2.5 * ∑' i, (selfWRLambda (i + 3) - 14) * V (i + 3)) +
      d * (∑' i, Z (2 * i + 1) ^ 2) ≤ 7.5 * ((∑' j, U j) - U 1) +
        k * (m + b / 5) ^ 2 - 55 * c * V 4 := by
  simpa only [selfWHCharge, Bool.false_eq_true, ite_false, ite_mul] using
    self_wh_scalar_with_charge false hc hc' w U V F Z m b hF hZ h₀ h₂ h₁ hz ho hE hu hv hs

end HarmonicMap
