module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Projection reserve for the two stress rows

III.1.16, `main.tex` lines 8310–8330. Include the cost on the full
even contraction in the angular reserve. The first positive part
in (RC) vanishes in row I and is bounded by `0.093 v` in row II.
-/

public section

namespace HarmonicMap

private theorem stress_reserve_cost {s Z v DH DF D₀ u a b rc : ℝ}
    (hs : 0.932 ≤ s) (hZ : 0 ≤ Z) (hZ' : Z ≤ 0.50) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : DH - D₀ ≤ u * v) (hf : DF - D₀ ≤ a + b * v)
    (hc : u / (72 * 0.932) + 0.015 * 0.50 * (a / 4 + b * (4 / 27)) ≤ rc) :
    max (DH - D₀) 0 / (18 * s) * (1 - v) +
      0.015 * max (DF - max D₀ DH) 0 * Z * v * (1 - v) ≤ rc := by
  have hv0 := sub_nonneg.mpr hv'
  have h₂ : v * (1 - v) ≤ 1 / 4 := by linarith only [sq_nonneg (v - 0.5)]
  have h₃ : v ^ 2 * (1 - v) ≤ 4 / 27 := by
    linarith only [mul_nonneg (sq_nonneg (v - 2 / 3)) (show 0 ≤ v + 1 / 3 by positivity)]
  refine le_trans (add_le_add ?_ ?_) hc
  · rw [div_mul_eq_mul_div]
    have h : max (DH - D₀) 0 * (1 - v) ≤ u / 4 := by
      have hp := max_le hh (mul_nonneg hu hv)
      linarith only [mul_le_mul_of_nonneg_right hp hv0, mul_le_mul_of_nonneg_left h₂ hu]
    exact (div_le_div₀ (by positivity) h (by norm_num : (0 : ℝ) < 18 * 0.932)
      (by linarith only [hs])).trans_eq (by rw [← div_mul_eq_div_div]; norm_num)
  · have hp : max (DF - max D₀ DH) 0 ≤ a + b * v :=
      max_le ((sub_le_sub_left (le_max_left D₀ DH) DF).trans hf) (by positivity)
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 0.015))
      hZ' hZ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hv hv0),
      mul_le_mul_of_nonneg_left h₂ ha, mul_le_mul_of_nonneg_left h₃ hb]

/-- The two bounds on (RC) after paying for the even contraction in III.1.16. -/
theorem self_stress_reserve {s Z R v β τ κ C cD DF rc : ℝ}
    (hs : 0.932 ≤ s) (hZ : 0 ≤ Z) (hZ' : Z ≤ 0.50)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hc : (β = 0.425 ∧ τ = 0.030 ∧ κ = 11.8 ∧ C = 0.078 ∧ cD = 0.522 ∧
            DF = 9.96 ∧ rc = 0.0073) ∨
          (β = 0.48 ∧ τ = 0.0475 ∧ κ = 14 ∧ C = 0.074 ∧ cD = 0.182 ∧
            DF = 10.1 ∧ rc = 0.009)) :
    let G := 0.36 + β * (0.756 - 7 * τ)
    let L := β * 0.60 ^ 2
    let J := 18 * β * (0.60 * (4.5 - 7.1 * 0.60))
    let DH := 26.25 * L + J
    let Lc := 62.5 * β * 0.60 * 1.55
    let D₀ := G / C - Lc ^ 2 * v / (32 * κ) - cD
    let RC := R * (max (DH - D₀) 0 / (18 * s) * (1 - v) +
      0.015 * max (DF - max D₀ DH) 0 * Z * v * (1 - v))
    DH ≤ DF ∧ 0 ≤ D₀ ∧ RC ≤ R * rc := by
  intro G L J DH Lc D₀ RC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hd : 7.068 - 1.617 * v ≤ D₀ := by
      norm_num [D₀, G, Lc]
      linarith only [hv]
    have hh : DH ≤ 5.12 := by norm_num [DH, L, J]
    have hpaid : DH ≤ D₀ := hh.trans ((show (5.12 : ℝ) ≤ 7.068 - 1.617 * v by
      linarith only [hv']).trans hd)
    refine ⟨by linarith only [hh], by linarith only [hd, hv'], ?_⟩
    unfold RC
    apply mul_le_mul_of_nonneg_left _ hR
    exact stress_reserve_cost hs hZ hZ' hv hv' (u := 0) (a := 2.892) (b := 1.617)
      le_rfl (by norm_num) (by norm_num) (by rw [zero_mul]; exact sub_nonpos.mpr hpaid)
      (by linarith only [hd]) (by norm_num)
  · have hd : 7.428 - 1.74 * v ≤ D₀ := by
      norm_num [D₀, G, Lc]
      linarith only [hv]
    have hh : DH ≤ 5.781 := by norm_num [DH, L, J]
    refine ⟨by linarith only [hh], by linarith only [hd, hv'], ?_⟩
    unfold RC
    apply mul_le_mul_of_nonneg_left _ hR
    exact stress_reserve_cost hs hZ hZ' hv hv' (u := 0.093) (a := 2.672) (b := 1.74)
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [hh, hd, hv'])
      (by linarith only [hd]) (by norm_num)

end HarmonicMap
