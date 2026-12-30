module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Projection reserve for the centered trial

III.1.14, `main.tex` lines 7984–7993. Retain the inverse estimate
of III.1.12 and use the cubic dependence on the even mass fraction.
-/

public section

namespace HarmonicMap

/-- The angular reserve pays the extra `.924` on the whole contraction.
The remaining cost in (RC) is at most `.0054 R₀`. -/
theorem self_centered_reserve {s Z R v : ℝ} (hZ : 0 ≤ Z) (hZ' : Z ≤ 0.50)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let β : ℝ := 0.4
    let a : ℝ := 0.58
    let b : ℝ := 0.42
    let c : ℝ := 1.6
    let Df : ℝ := 61.5
    let Tf : ℝ := 92.07
    let K := 3.5 * a + 15.75 * b
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let D' := 0.72 * ((110 * L + 5 * J) / 7)
    let Af := β * (Tf ^ 2 / Df - 31.25 * c ^ 2) - 35 * L - D'
    let DF := 26.25 * L + D' - β * K ^ 2 / Df + (β * Tf * K / Df + D') ^ 2 / Af
    let G := 0.36 + 3 * 0.02 / 11 + β * (2.5 * (2.25 * b ^ 2) - a * (4.5 - 7.1 * a))
    let Lc := 62.5 * β * a * c
    let DH := 26.25 * L + J
    let D₀ := G / 0.08353 - Lc ^ 2 * v / (32 * 8.5) - 0.924
    let RC := R * (max (DH - D₀) 0 / (18 * s) * (1 - v) +
      0.015 * max (DF - max D₀ DH) 0 * Z * v * (1 - v))
    DH ≤ DF ∧ 0 ≤ D₀ ∧ RC ≤ R * 0.0054 := by
  intro β a b c Df Tf K L J D' Af DF G Lc DH D₀ RC
  have hd : 7.14 - 1.98 * v ≤ D₀ := by
    unfold D₀ G Lc β a b c
    norm_num
    linarith only [hv]
  have hH : DH ≤ 5.13 := by norm_num [DH, J, L, β, a]
  have hf : DF ≤ 8.906 := by
    norm_num [DF, Af, D', L, J, Tf, K, b, a, Df, c, β]
  have hD : DH ≤ D₀ := hH.trans ((show (5.13 : ℝ) ≤ 7.14 - 1.98 * v by
    linarith only [hv']).trans hd)
  refine ⟨?_, by linarith only [hd, hv'], ?_⟩
  · norm_num [DH, DF, Af, D', L, J, Tf, K, b, a, Df, c, β]
  unfold RC
  rw [max_eq_right (sub_nonpos.mpr hD), zero_div, zero_mul, zero_add, max_eq_left hD]
  apply mul_le_mul_of_nonneg_left _ hR
  have hp : max (DF - D₀) 0 ≤ 1.766 + 1.98 * v :=
    max_le ((sub_le_sub hf hd).trans_eq (by ring)) (by positivity)
  have h : 0.015 * max (DF - D₀) 0 * Z ≤ 0.015 * (1.766 + 1.98 * v) * 0.50 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hZ' hZ (by positivity)
  have hcube : (1.766 + 1.98 * v) * v * (1 - v) ≤ 0.72 := by
    linarith only [hv', mul_nonneg (sq_nonneg (v - 0.582))
      (show 0 ≤ 1.98 * v + 2.09072 by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hv (sub_nonneg.mpr hv')), hcube]

end HarmonicMap
