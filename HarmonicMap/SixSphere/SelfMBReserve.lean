module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Reserve for the retained mean in (MB1)

III.1.25, `main.tex` lines 10040–10056. At κ = 7.1 the rounded
coefficient of the cubic reserve term increases from 2.336 to 2.961.
Use the bound on v(1-v) for the increment .625.
-/

public section

namespace HarmonicMap

/-- After the charge .164 on the even contraction, the extra cost
is at most .00105 times the normalized mass R₀ v_*. -/
theorem self_mb_reserve {s Z R v : ℝ} (hZ : 0 ≤ Z)
    (hZ' : Z ≤ 0.448) (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let β : ℝ := 0.4
    let a : ℝ := 0.57
    let b : ℝ := 0.43
    let c : ℝ := 1.82
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let DH := 26.25 * L + J
    let G := 0.36 + β * (2.5 * (2.25 * b ^ 2) - a * (4.5 - 7.1 * a))
    let Lc := 62.5 * β * a * c
    let D₀ := G / 0.080 - Lc ^ 2 * v / (32 * 7.1) - 0.164
    let RC := R * (max (DH - D₀) 0 / (18 * s) * (1 - v) +
      0.015 * max (11.2 - max D₀ DH) 0 * Z * v * (1 - v))
    DH ≤ 11.2 ∧ 0 ≤ D₀ ∧ RC ≤ R * (0.0076 + 0.00105 * v) := by
  intro β a b c L J DH G Lc D₀ RC
  have hd : 8.40 - 2.961 * v - 0.164 ≤ D₀ := by
    norm_num [D₀, G, Lc, β, a, b, c]
    linarith only [hv]
  have hh : DH ≤ 5.271 := by norm_num [DH, J, L, β, a]
  have hpaid : DH ≤ D₀ := hh.trans ((show (5.271 : ℝ) ≤ 8.40 - 2.961 * v - 0.164 by
    linarith only [hv']).trans hd)
  refine ⟨by linarith only [hh], by linarith only [hd, hv'], ?_⟩
  have hp : max (11.2 - max D₀ DH) 0 ≤ 3.1 + 2.961 * v := by
    rw [max_eq_left hpaid]
    exact max_le (by linarith only [hd]) (by positivity)
  have h : 0.015 * max (11.2 - max D₀ DH) 0 * Z ≤ 0.015 * (3.1 + 2.961 * v) * 0.448 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hZ' hZ (by positivity)
  unfold RC
  rw [max_eq_right (sub_nonpos.mpr hpaid), zero_div, zero_mul, zero_add]
  apply mul_le_mul_of_nonneg_left _ hR
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hv (sub_nonneg.mpr hv')),
    sq_nonneg (v - 0.5), mul_nonneg hv (sq_nonneg (v - 0.5)),
    mul_nonneg (sq_nonneg (v - 2 / 3)) (show 0 ≤ v + 1 / 3 by positivity)]

end HarmonicMap
