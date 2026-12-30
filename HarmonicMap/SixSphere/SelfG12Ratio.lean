module

public import HarmonicMap.SixSphere.SelfG12Moments
public import HarmonicMap.SixSphere.SelfG12Product
public import HarmonicMap.SixSphere.SelfStressLarge
import Mathlib.Algebra.BigOperators.Field

/-!
# The six-axis pair ratio for (G12)

III.1.20, `main.tex` lines 8930–8958. Apply the reciprocal pair
identity and Cauchy in units of the mean. The two-point comparison
then gives the ratio at the lower endpoint and the interpolation node.
-/

open Finset

public section

namespace HarmonicMap

private theorem g_twelve_cauchy {x : Fin 6 → ℝ} {y v : ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∑ i, x i = 6 * y) (hv : ∑ i, (x i - y) ^ 2 = 7 * v) (hy : 0 < y) :
    (42 * v) ^ 2 ≤
      (∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2)) *
        (((∑ i, x i ^ 3) * (∑ i, 1 / x i) - (6 * y) ^ 2) / 4) := by
  let z := fun i => x i / y
  have hs' : ∑ i, z i = ((6 : ℕ) : ℝ) := by
    unfold z
    rw [← sum_div, hs, mul_div_cancel_right₀ _ hy.ne', Nat.cast_ofNat]
  have hv' : ∑ i, (z i - 1) ^ 2 = 7 * v / y ^ 2 := by
    have he (i) : z i - 1 = (x i - y) / y := by unfold z; field_simp
    simp only [he, div_pow, ← sum_div, hv]
  have hQ (i j) : (z i - z j) ^ 2 * (4 * z i * z j / (z i + z j) ^ 2) =
      (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2) / y ^ 2 := by
    have hi := hx i
    have hj := hx j
    unfold z
    rw [← sub_div, ← add_div]
    field_simp
  have hI (i) : 1 / z i = y * (1 / x i) := by
    have hi := hx i
    unfold z
    field_simp
  have hP (i) : z i ^ 3 = x i ^ 3 / y ^ 3 := div_pow _ _ _
  have h := self_ea_cauchy (x := z) (fun i => div_pos (hx i) hy) hs'
  rw [Nat.cast_ofNat, hv'] at h
  simp only [hQ, hI, hP, ← sum_div, ← mul_sum] at h
  apply (div_le_div_iff_of_pos_right (pow_pos hy 4)).mp
  convert! h using 1 <;> field_simp <;> ring_nf

private theorem g_twelve_identity {y b V : ℝ} (hy : 0 < y) (hb : 0 < b)
    (hVb : V = (y - 0.53) * (b - y)) :
    let P := y ^ 3 + V * (y + 0.53 + b)
    let I := (1 + V / (0.53 * b)) / y
    ((6 * P * (6 * I) - (6 * y) ^ 2) / 4) * (4 * b * 0.53 / (b + 0.53) ^ 2) = 36 * V := by
  intro P I
  unfold P I
  rw [hVb]
  field_simp
  ring

/-- The weighted pair ratio on the first six axes in the range of (G12). -/
theorem self_g_twelve_ratio {x : Fin 6 → ℝ} {y v : ℝ}
    (hx : ∀ i, 0.53 ≤ x i ∧ x i ≤ 1.89) (hs : ∑ i, x i = 6 * y)
    (hv : ∑ i, (x i - y) ^ 2 = 7 * v) (hy : 1.14 ≤ y) (hy' : y ≤ 7 / 6)
    (hv0 : 0.059 ≤ v) (hv' : v ≤ 0.088) :
    0.810 ≤ (∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2)) /
      (42 * v) := by
  let V := 7 * v / 6
  let b := y + V / (y - 0.53)
  let P := y ^ 3 + V * (y + 0.53 + b)
  let I := (1 + V / (0.53 * b)) / y
  let J := (6 * P * (6 * I) - (6 * y) ^ 2) / 4
  let R := 4 * b * 0.53 / (b + 0.53) ^ 2
  let Q := ∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2)
  have hx₀ (i) : 0 < x i := lt_of_lt_of_le (by norm_num) (hx i).1
  have hy₀ : 0 < y := by linarith only [hy]
  have hg : 0 < y - 0.53 := by linarith only [hy]
  have hV : 0 ≤ V := by unfold V; linarith only [hv0]
  have hV' : V ≤ 0.103 := by unfold V; linarith only [hv']
  have hb : 0.53 ≤ b := by
    unfold b
    linarith only [hy, div_nonneg hV hg.le]
  have hb₀ : 0 < b := by linarith only [hb]
  have hb' : b ≤ 1.34 := by
    have h : V / (y - 0.53) ≤ 0.17 := (div_le_iff₀ hg).mpr (by linarith only [hy, hV'])
    unfold b
    linarith only [hy', h]
  have hVb : V = (y - 0.53) * (b - y) := by
    unfold b
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hg.ne']
  have hR : 0.810 ≤ R := le_trans (by norm_num)
    (self_stress_ratio_endpoint (by norm_num) le_rfl hb hb')
  have hQ : 0 ≤ Q := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    have hi := hx₀ i
    have hj := hx₀ j
    positivity
  have hm := self_g_twelve_moments hx hs
    (show ∑ i, (x i - y) ^ 2 = 6 * V by rw [hv]; unfold V; ring) hy₀ hV hb₀ hVb
    (self_g_twelve_product hy hy' hV hV')
  have hc : (42 * v) ^ 2 ≤ Q * J := by
    refine (g_twelve_cauchy hx₀ hs hv hy₀).trans (mul_le_mul_of_nonneg_left ?_ hQ)
    exact div_le_div_of_nonneg_right (sub_le_sub hm le_rfl) (by norm_num)
  have hJR : J * R = 42 * v := (g_twelve_identity hy₀ hb₀ hVb).trans (by unfold V; ring)
  have hv₀ : 0 < 42 * v := by linarith only [hv0]
  refine hR.trans ((le_div_iff₀ hv₀).mpr (le_of_mul_le_mul_right ?_ hv₀))
  calc
    _ = (42 * v) ^ 2 * R := by ring
    _ ≤ Q * J * R := mul_le_mul_of_nonneg_right hc (by linarith only [hR])
    _ = Q * (42 * v) := by rw [mul_assoc, hJR]

end HarmonicMap
