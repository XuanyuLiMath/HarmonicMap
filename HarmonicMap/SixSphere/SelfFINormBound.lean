module

public import HarmonicMap.SixSphere.SelfFIRows
public import HarmonicMap.SixSphere.SelfFINormRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace-free norm from the residual estimates

III.3D.1, `main.tex` lines 12962–12978, (FI3). Remove the constant
offset and expand the square using the signed pairing with δ.
The estimates involve no division by the spread.
-/

open Finset

public section

namespace HarmonicMap

/-- The centered cubic coefficients satisfy the second bound in (FI3). -/
theorem self_fi_norm_bound (C δ D : Fin 6 → ℝ) {J v s η d : ℝ}
    (hj : 14.9 < J) (hj' : J < 15.51) (hη : |η| ≤ 0.48) (hs : 0 ≤ s)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (hv' : v < 0.059)
    (hc : ∀ i, C i = -(8 / Real.sqrt 6237 * Real.sqrt s) * (J * δ i + D i) + d)
    (hp : ∑ i, δ i * D i ≤ (3.86 * η + (1.47 * Real.sqrt v + 0.053)) * (7 * v))
    (hd : ∑ i, D i ^ 2 ≤ ((9.1 * Real.sqrt v + 0.053) * Real.sqrt (7 * v)) ^ 2) :
    ∑ i, (C i - (∑ j, C j) / 6) ^ 2 ≤ s * v * (18.8 + 8.4 * η) := by
  have hv₇ : 0 ≤ 7 * v := hv ▸ sum_nonneg (s := univ) (fun i _ => sq_nonneg (δ i))
  have hv₀ : 0 ≤ v := by linarith only [hv₇]
  have hm : Real.sqrt v ≤ 0.243 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.le.trans (by norm_num)⟩
  let B := J ^ 2 + 2 * J * (3.86 * η + (1.47 * Real.sqrt v + 0.053)) +
    (9.1 * Real.sqrt v + 0.053) ^ 2
  have hn : ∑ i, (J * δ i + D i) ^ 2 ≤ B * (7 * v) := by
    have he (i) : (J * δ i + D i) ^ 2 =
        J ^ 2 * δ i ^ 2 + 2 * J * (δ i * D i) + D i ^ 2 := by ring
    simp only [he, sum_add_distrib, ← mul_sum, hv]
    rw [mul_pow, Real.sq_sqrt hv₇] at hd
    unfold B
    linarith only [hd, mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * J by linarith only [hj])]
  have hb : 7 * (64 / 6237) * B ≤ 18.8 + 8.4 * η :=
    self_fi_norm_rates hj hj' (Real.sqrt_nonneg _) hm hη
  refine (self_fi_center C (fun i => J * δ i + D i) _ d hc).trans
    ((mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans ?_)
  rw [neg_sq, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hs]
  linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hs hv₀)]

end HarmonicMap
