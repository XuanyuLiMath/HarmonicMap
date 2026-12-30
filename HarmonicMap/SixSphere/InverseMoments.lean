module

public import HarmonicMap.SixSphere.LengthComparison
public import HarmonicMap.SixSphere.LengthBeta

/-!
# From the comparisons (E.IM) to an admissible constant

`main.tex` lines 3447–3571. For `x_i ≥ 0`, `∑ x_i = 7`, `φ = (∑ x_i ξ_i²)^{1/2}` on `S⁶`, the
reverse–Hölder constant `chiRatioBound` and the factor `b` of `HarmonicMap.LengthComparison`
control the negative moments `χ_i, Γ_i, ν_ij` of `φ`. This file assembles the four comparisons of
(E.IM) into the conditions on the constant `C` in (E.ID), and bounds `k_i` and `b(x_i)` from below
and above. No gamma functions are used: the ratio bounds come from the one–dimensional Beta
integrals `lapB` of `main.tex` line 3496.
-/

open MeasureTheory Real

@[expose] public section

namespace HarmonicMap

/-! ### Arithmetic of `spread`, `k_i` and `b` -/

/-- `b(x) > 0` for `x ≥ 0`. -/
theorem bVal_pos {x : ℝ} (hx : 0 ≤ x) : 0 < bVal x := by
  have hden : (0 : ℝ) < 49 + 50 * x := by linarith
  have heq : bVal x = (8 * x ^ 2 + 42 * x + 49) / (49 + 50 * x) := by
    rw [bVal]; field_simp; ring
  rw [heq]
  apply div_pos _ hden
  nlinarith [sq_nonneg x, hx]

/-- `b(x) ≤ B` from `8x² + 42x + 49 ≤ B(49 + 50x)` (for `x ≥ 0`). -/
theorem bVal_le {x B : ℝ} (hx : 0 ≤ x)
    (hB : 8 * x ^ 2 + 42 * x + 49 ≤ B * (49 + 50 * x)) : bVal x ≤ B := by
  have hden : (0 : ℝ) < 49 + 50 * x := by linarith
  rw [show bVal x = (8 * x ^ 2 + 42 * x + 49) / (49 + 50 * x) by rw [bVal]; field_simp; ring,
    div_le_iff₀ hden]
  linarith

/-- `b(x) ≤ 1` for `0 ≤ x ≤ 1`. -/
theorem bVal_le_one {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : bVal x ≤ 1 := by
  apply bVal_le hx; nlinarith [hx, hx1]

/-- `k_i ≥ k_0 = 7/(1+d)` when `(10 - 4d) x_i ≤ 28 (1 + d)` (`main.tex` line 3474). -/
theorem kVal_ge_k0 {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin 7)
    (hb : (10 - 4 * spread x) * x i ≤ 28 * (1 + spread x)) :
    7 / (1 + spread x) ≤ kVal x i := by
  have hs := spread_nonneg x
  have hxi := hx i
  have h1d : 0 < 1 + spread x := by linarith
  have hD : 0 < 7 * (1 + spread x) + 2 * (x i) ^ 2 := by nlinarith [sq_nonneg (x i)]
  rw [kVal, div_le_div_iff₀ h1d hD]
  nlinarith [mul_nonneg hxi (sub_nonneg.mpr hb), sq_nonneg (x i)]

/-- `m ≤ k_i` from `m (7(1+d) + 2x_i²) ≤ (7 + 2x_i)²`. -/
theorem kVal_ge {x : Fin 7 → ℝ} (i : Fin 7) {m : ℝ}
    (h : m * (7 * (1 + spread x) + 2 * (x i) ^ 2) ≤ (7 + 2 * x i) ^ 2) : m ≤ kVal x i := by
  have hD : 0 < 7 * (1 + spread x) + 2 * (x i) ^ 2 := by
    nlinarith [sq_nonneg (x i), spread_nonneg x]
  rw [kVal, le_div_iff₀ hD]; linarith

/-- Each centered square is at most the (unnormalized) spread: `(x_i - 1)² ≤ 7 d`. -/
theorem sq_sub_one_le (x : Fin 7 → ℝ) (i : Fin 7) : (x i - 1) ^ 2 ≤ 7 * spread x := by
  have h7 : 7 * spread x = ∑ j, (x j - 1) ^ 2 := by rw [spread]; ring
  rw [h7]
  exact Finset.single_le_sum (f := fun j => (x j - 1) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

/-! ### The core reduction

From the four comparisons of (E.IM), if `χ_i ≤ (1+η) Γ_i²` and `ν_ii ≤ 18 c Γ_i⁴` for all `i`, and
the three arithmetic conditions hold, then `C` is an inverse-moment constant. -/

/-- A constant `C` is admissible if `χ_i ≤ (1 + η) Γ_i²`, `ν_ii ≤ 18 c Γ_i⁴` and the three numerical
conditions hold. -/
theorem isInverseMomentConstant_of_wide {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hd : spread x ≤ 1.51) {s C η cinv : ℝ}
    (hη : 0 ≤ η) (hcinv : 0 ≤ cinv)
    (hchi : ∀ i, lengthChi x i ≤ (1 + η) * lengthGamma x i ^ 2)
    (hnu : ∀ i, lengthNuDiag x i ≤ 18 * cinv * lengthGamma x i ^ 4)
    (hC1 : cinv ≤ C) (hC2 : 1 + η ≤ 18 * s * C)
    (hC3 : cinv * η ≤ (C - cinv) * (18 * s * C - 1 - η)) :
    IsInverseMomentConstant s x C := by
  refine ⟨η, cinv, hη, hcinv, hchi, ?_, hC1, hC2, hC3⟩
  intro i j hij
  have h18c : (0 : ℝ) ≤ 18 * cinv := by linarith
  have hcs := lengthNu_le_sqrt hx hsum hd i j hij
  have hsqi : Real.sqrt (lengthNuDiag x i) ≤ Real.sqrt (18 * cinv) * lengthGamma x i ^ 2 := by
    have h := Real.sqrt_le_sqrt (hnu i)
    rwa [show 18 * cinv * lengthGamma x i ^ 4 = (18 * cinv) * (lengthGamma x i ^ 2) ^ 2 by ring,
      Real.sqrt_mul h18c, Real.sqrt_sq (sq_nonneg _)] at h
  have hsqj : Real.sqrt (lengthNuDiag x j) ≤ Real.sqrt (18 * cinv) * lengthGamma x j ^ 2 := by
    have h := Real.sqrt_le_sqrt (hnu j)
    rwa [show 18 * cinv * lengthGamma x j ^ 4 = (18 * cinv) * (lengthGamma x j ^ 2) ^ 2 by ring,
      Real.sqrt_mul h18c, Real.sqrt_sq (sq_nonneg _)] at h
  have hstep : Real.sqrt (lengthNuDiag x i) * Real.sqrt (lengthNuDiag x j)
      ≤ (Real.sqrt (18 * cinv) * lengthGamma x i ^ 2)
        * (Real.sqrt (18 * cinv) * lengthGamma x j ^ 2) :=
    mul_le_mul hsqi hsqj (Real.sqrt_nonneg _) (by positivity)
  have hsq18 : Real.sqrt (18 * cinv) * Real.sqrt (18 * cinv) = 18 * cinv :=
    Real.mul_self_sqrt h18c
  calc lengthNu x i j
      ≤ Real.sqrt (lengthNuDiag x i) * Real.sqrt (lengthNuDiag x j) := hcs
    _ ≤ (Real.sqrt (18 * cinv) * lengthGamma x i ^ 2)
          * (Real.sqrt (18 * cinv) * lengthGamma x j ^ 2) := hstep
    _ = (Real.sqrt (18 * cinv) * Real.sqrt (18 * cinv))
          * (lengthGamma x i * lengthGamma x j) ^ 2 := by ring
    _ = 18 * cinv * (lengthGamma x i * lengthGamma x j) ^ 2 := by rw [hsq18]

/-! ### Row helpers -/

/-- `χ_i ≤ (1+η) Γ_i²` from `chiRatioBound m ≤ 1 + η` and `2 < m ≤ k_i`. -/
theorem chi_row_wide {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1.51) (i : Fin 7) {m η : ℝ} (hm : 2 < m) (hmk : m ≤ kVal x i)
    (hr : chiRatioBound m ≤ 1 + η) :
    lengthChi x i ≤ (1 + η) * lengthGamma x i ^ 2 :=
  (lengthChi_le hx hsum hd i hm hmk).trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))

/-- `ν_ii ≤ 18 c Γ_i⁴` from `b(x_i)·chiRatioBound m ≤ 18 c` and `2 < m ≤ k_i`. -/
theorem nuDiag_row_wide {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1.51) (i : Fin 7) {m c : ℝ} (hm : 2 < m) (hmk : m ≤ kVal x i)
    (hbr : bVal (x i) * chiRatioBound m ≤ 18 * c) :
    lengthNuDiag x i ≤ 18 * c * lengthGamma x i ^ 4 := by
  have hchi := lengthChi_le hx hsum hd i hm hmk
  have hb : 0 < bVal (x i) := bVal_pos (hx i)
  calc lengthNuDiag x i
      ≤ bVal (x i) * lengthChi x i * lengthGamma x i ^ 2 := lengthNuDiag_le hx hsum hd i
    _ ≤ bVal (x i) * (chiRatioBound m * lengthGamma x i ^ 2) * lengthGamma x i ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchi hb.le) (sq_nonneg _)
    _ = (bVal (x i) * chiRatioBound m) * lengthGamma x i ^ 4 := by ring
    _ ≤ 18 * c * lengthGamma x i ^ 4 := mul_le_mul_of_nonneg_right hbr (by positivity)

/-! ### The table -/

/-- Part II specialization of `isInverseMomentConstant_of_wide`. -/
theorem isInverseMomentConstant_of {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hd : spread x ≤ 1.35) {s C η cinv : ℝ}
    (hη : 0 ≤ η) (hcinv : 0 ≤ cinv)
    (hchi : ∀ i, lengthChi x i ≤ (1 + η) * lengthGamma x i ^ 2)
    (hnu : ∀ i, lengthNuDiag x i ≤ 18 * cinv * lengthGamma x i ^ 4)
    (hC1 : cinv ≤ C) (hC2 : 1 + η ≤ 18 * s * C)
    (hC3 : cinv * η ≤ (C - cinv) * (18 * s * C - 1 - η)) :
    IsInverseMomentConstant s x C :=
  isInverseMomentConstant_of_wide hx hsum (hd.trans (by norm_num)) hη hcinv hchi hnu hC1 hC2 hC3

/-- Part II specialization of `chi_row_wide`. -/
theorem chi_row {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1.35) (i : Fin 7) {m η : ℝ} (hm : 2 < m) (hmk : m ≤ kVal x i)
    (hr : chiRatioBound m ≤ 1 + η) :
    lengthChi x i ≤ (1 + η) * lengthGamma x i ^ 2 :=
  chi_row_wide hx hsum (hd.trans (by norm_num)) i hm hmk hr

/-- Part II specialization of `nuDiag_row_wide`. -/
theorem nuDiag_row {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1.35) (i : Fin 7) {m c : ℝ} (hm : 2 < m) (hmk : m ≤ kVal x i)
    (hbr : bVal (x i) * chiRatioBound m ≤ 18 * c) :
    lengthNuDiag x i ≤ 18 * c * lengthGamma x i ^ 4 :=
  nuDiag_row_wide hx hsum (hd.trans (by norm_num)) i hm hmk hbr

end HarmonicMap
