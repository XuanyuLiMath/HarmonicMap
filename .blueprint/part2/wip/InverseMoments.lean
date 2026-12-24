module

public import P2.LengthComparison
public import P2.LengthBeta

/-!
# II.C.1: the inverse–moment constant table

`main.tex` lines 3447–3571.  For `x_i ≥ 0`, `∑ x_i = 7`, `φ = (∑ x_i ξ_i²)^{1/2}` on `S⁶`, the
reverse–Hölder constant `chiRatioBound` and the factor `b` of `HarmonicMap.LengthComparison` control
the negative moments `χ_i, Γ_i, ν_ij` of `φ`.  This file assembles the four comparisons of (E.IM)
into the admissible–constant inequalities (E.ID) and proves the six rows of
`inverseMomentConstant_table`.  No gamma functions are used: the ratio bounds come from the
one–dimensional Beta integrals `lapB` of `main.tex` line 3531.
-/

open MeasureTheory Real

@[expose] public section

namespace HarmonicMap

/-! ### Arithmetic of `spread`, `k_i` and `b` -/

/-- `spread x ≥ 0`. -/
theorem spread_nonneg (x : Fin 7 → ℝ) : 0 ≤ spread x := by
  rw [spread]
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun i _ => by positivity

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

theorem isInverseMomentConstant_of {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hd : spread x ≤ 1.35) {s C η cinv : ℝ}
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
theorem chi_row {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1.35) (i : Fin 7) {m η : ℝ} (hm : 2 < m) (hmk : m ≤ kVal x i)
    (hr : chiRatioBound m ≤ 1 + η) :
    lengthChi x i ≤ (1 + η) * lengthGamma x i ^ 2 :=
  (lengthChi_le hx hsum hd i hm hmk).trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))

/-- `ν_ii ≤ 18 c Γ_i⁴` from `b(x_i)·chiRatioBound m ≤ 18 c` and `2 < m ≤ k_i`. -/
theorem nuDiag_row {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1.35) (i : Fin 7) {m c : ℝ} (hm : 2 < m) (hmk : m ≤ kVal x i)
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

/-- **II.C.1, the table after (E.IM)** (`main.tex` lines 3519–3530): admissible constants `C` in
(E.ID) on six ranges of `x` and `s`. -/
theorem inverseMomentConstant_table {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    {s : ℝ} :
    ((∀ i, x i ≤ 2.6) → spread x ≤ 1.35 → 0.759 ≤ s → IsInverseMomentConstant s x 0.17) ∧
    (spread x ≤ 0.40 → 0.797 ≤ s → IsInverseMomentConstant s x 0.10) ∧
    (spread x ≤ 0.20 → 0.84 ≤ s → IsInverseMomentConstant s x 0.09) ∧
    ((∀ i, x i ≤ 1.95) → spread x ≤ 0.20 → 0.955 ≤ s → IsInverseMomentConstant s x 0.082) ∧
    ((∀ i, 0.16 ≤ x i ∧ x i ≤ 1.84) → spread x ≤ 0.1176 → 0.9769 ≤ s →
      IsInverseMomentConstant s x 0.078) ∧
    ((∀ i, 0.307 ≤ x i ∧ x i ≤ 1.693) → spread x ≤ 0.08 → 0.9769 ≤ s →
      IsInverseMomentConstant s x 0.074) := by
  have hs0 := spread_nonneg x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Row 1: `d ≤ 1.35`, `X ≤ 2.6`, `η = .5`, `c = .099`, `m = 140/47`, `R ≤ 3/2`, `b ≤ 1.188`
    intro hX hdr hs
    have h1d : 0 < 1 + spread x := by linarith
    have hcr : chiRatioBound (140 / 47) ≤ 3 / 2 := chiRatioBound_r1
    have hcrn : 0 ≤ chiRatioBound (140 / 47) := chiRatioBound_nonneg (by norm_num)
    refine isInverseMomentConstant_of hx hsum hdr (η := 0.5) (cinv := 0.099)
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_
    · intro i
      have hb : (10 - 4 * spread x) * x i ≤ 28 * (1 + spread x) := by
        nlinarith [hx i, hX i, hs0, mul_nonneg hs0 (hx i)]
      have hk0 : (140 / 47 : ℝ) ≤ 7 / (1 + spread x) := by rw [le_div_iff₀ h1d]; nlinarith [hdr]
      have hkge : (140 / 47 : ℝ) ≤ kVal x i := le_trans hk0 (kVal_ge_k0 hx i hb)
      exact chi_row hx hsum hdr i (by norm_num) hkge (by linarith)
    · intro i
      have hb : (10 - 4 * spread x) * x i ≤ 28 * (1 + spread x) := by
        nlinarith [hx i, hX i, hs0, mul_nonneg hs0 (hx i)]
      have hk0 : (140 / 47 : ℝ) ≤ 7 / (1 + spread x) := by rw [le_div_iff₀ h1d]; nlinarith [hdr]
      have hkge : (140 / 47 : ℝ) ≤ kVal x i := le_trans hk0 (kVal_ge_k0 hx i hb)
      have hb2 : bVal (x i) ≤ 1.188 := by
        apply bVal_le (hx i)
        nlinarith [mul_nonneg (hx i) (show (0 : ℝ) ≤ 2.6 - x i by linarith [hX i]), hX i]
      refine nuDiag_row hx hsum hdr i (by norm_num) hkge ?_
      calc bVal (x i) * chiRatioBound (140 / 47) ≤ 1.188 * (3 / 2) :=
            mul_le_mul hb2 hcr hcrn (by norm_num)
        _ ≤ 18 * 0.099 := by norm_num
    · nlinarith [hs]
    · nlinarith [hs]
  · -- Row 2: `d ≤ .40`, `η = .098`, `c = .073`, `m = 5`, `R ≤ 192/175`, `b ≤ 1.1976`
    intro hdr hs
    have hd' : spread x ≤ 1.35 := by linarith
    have h1d : 0 < 1 + spread x := by linarith
    have hcr : chiRatioBound 5 ≤ 192 / 175 := chiRatioBound_r2
    have hcrn : 0 ≤ chiRatioBound 5 := chiRatioBound_nonneg (by norm_num)
    refine isInverseMomentConstant_of hx hsum hd' (η := 0.098) (cinv := 0.073)
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_
    · intro i
      have hxub : x i ≤ 2.674 := by nlinarith [sq_sub_one_le x i, hdr, hx i]
      have hb : (10 - 4 * spread x) * x i ≤ 28 * (1 + spread x) := by
        nlinarith [hx i, hxub, hs0, mul_nonneg hs0 (hx i)]
      have hk0 : (5 : ℝ) ≤ 7 / (1 + spread x) := by rw [le_div_iff₀ h1d]; nlinarith [hdr]
      have hkge : (5 : ℝ) ≤ kVal x i := le_trans hk0 (kVal_ge_k0 hx i hb)
      exact chi_row hx hsum hd' i (by norm_num) hkge (by linarith)
    · intro i
      have hxub : x i ≤ 2.674 := by nlinarith [sq_sub_one_le x i, hdr, hx i]
      have hb : (10 - 4 * spread x) * x i ≤ 28 * (1 + spread x) := by
        nlinarith [hx i, hxub, hs0, mul_nonneg hs0 (hx i)]
      have hk0 : (5 : ℝ) ≤ 7 / (1 + spread x) := by rw [le_div_iff₀ h1d]; nlinarith [hdr]
      have hkge : (5 : ℝ) ≤ kVal x i := le_trans hk0 (kVal_ge_k0 hx i hb)
      have hb2 : bVal (x i) ≤ 1.1976 := by
        apply bVal_le (hx i)
        nlinarith [mul_nonneg (hx i) (show (0 : ℝ) ≤ 2.674 - x i by linarith), hxub]
      refine nuDiag_row hx hsum hd' i (by norm_num) hkge ?_
      calc bVal (x i) * chiRatioBound 5 ≤ 1.1976 * (192 / 175) :=
            mul_le_mul hb2 hcr hcrn (by norm_num)
        _ ≤ 18 * 0.073 := by norm_num
    · nlinarith [hs]
    · nlinarith [hs]
  · -- Row 3: `d ≤ .20`, `η = .0699`, `c = .0714`, `m = 35/6`, `R ≤ 1.0699`, `b ≤ 1.2`
    intro hdr hs
    have hd' : spread x ≤ 1.35 := by linarith
    have h1d : 0 < 1 + spread x := by linarith
    have hcr : chiRatioBound (35 / 6) ≤ 1.0699 := chiRatioBound_r34
    have hcrn : 0 ≤ chiRatioBound (35 / 6) := chiRatioBound_nonneg (by norm_num)
    refine isInverseMomentConstant_of hx hsum hd' (η := 0.0699) (cinv := 0.0714)
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_
    · intro i
      have hxub : x i ≤ 2.184 := by nlinarith [sq_sub_one_le x i, hdr, hx i]
      have hb : (10 - 4 * spread x) * x i ≤ 28 * (1 + spread x) := by
        nlinarith [hx i, hxub, hs0, mul_nonneg hs0 (hx i)]
      have hk0 : (35 / 6 : ℝ) ≤ 7 / (1 + spread x) := by rw [le_div_iff₀ h1d]; nlinarith [hdr]
      have hkge : (35 / 6 : ℝ) ≤ kVal x i := le_trans hk0 (kVal_ge_k0 hx i hb)
      exact chi_row hx hsum hd' i (by norm_num) hkge (by linarith)
    · intro i
      have hxub : x i ≤ 2.184 := by nlinarith [sq_sub_one_le x i, hdr, hx i]
      have hb : (10 - 4 * spread x) * x i ≤ 28 * (1 + spread x) := by
        nlinarith [hx i, hxub, hs0, mul_nonneg hs0 (hx i)]
      have hk0 : (35 / 6 : ℝ) ≤ 7 / (1 + spread x) := by rw [le_div_iff₀ h1d]; nlinarith [hdr]
      have hkge : (35 / 6 : ℝ) ≤ kVal x i := le_trans hk0 (kVal_ge_k0 hx i hb)
      have hb2 : bVal (x i) ≤ 1.2 := by
        apply bVal_le (hx i)
        nlinarith [mul_nonneg (hx i) (show (0 : ℝ) ≤ 2.184 - x i by linarith), hxub]
      refine nuDiag_row hx hsum hd' i (by norm_num) hkge ?_
      calc bVal (x i) * chiRatioBound (35 / 6) ≤ 1.2 * 1.0699 :=
            mul_le_mul hb2 hcr hcrn (by norm_num)
        _ ≤ 18 * 0.0714 := by norm_num
    · nlinarith [hs]
    · nlinarith [hs]
  · -- Row 4: `d ≤ .20`, `X ≤ 1.95`, `η = .0699`, `c = .0665`, `m = 35/6`, `R ≤ 1.0699`, `b ≤ 1.117`
    intro hX hdr hs
    have hd' : spread x ≤ 1.35 := by linarith
    have h1d : 0 < 1 + spread x := by linarith
    have hcr : chiRatioBound (35 / 6) ≤ 1.0699 := chiRatioBound_r34
    have hcrn : 0 ≤ chiRatioBound (35 / 6) := chiRatioBound_nonneg (by norm_num)
    refine isInverseMomentConstant_of hx hsum hd' (η := 0.0699) (cinv := 0.0665)
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_
    · intro i
      have hb : (10 - 4 * spread x) * x i ≤ 28 * (1 + spread x) := by
        nlinarith [hx i, hX i, hs0, mul_nonneg hs0 (hx i)]
      have hk0 : (35 / 6 : ℝ) ≤ 7 / (1 + spread x) := by rw [le_div_iff₀ h1d]; nlinarith [hdr]
      have hkge : (35 / 6 : ℝ) ≤ kVal x i := le_trans hk0 (kVal_ge_k0 hx i hb)
      exact chi_row hx hsum hd' i (by norm_num) hkge (by linarith)
    · intro i
      have hb : (10 - 4 * spread x) * x i ≤ 28 * (1 + spread x) := by
        nlinarith [hx i, hX i, hs0, mul_nonneg hs0 (hx i)]
      have hk0 : (35 / 6 : ℝ) ≤ 7 / (1 + spread x) := by rw [le_div_iff₀ h1d]; nlinarith [hdr]
      have hkge : (35 / 6 : ℝ) ≤ kVal x i := le_trans hk0 (kVal_ge_k0 hx i hb)
      have hb2 : bVal (x i) ≤ 1.117 := by
        apply bVal_le (hx i)
        nlinarith [mul_nonneg (hx i) (show (0 : ℝ) ≤ 1.95 - x i by linarith [hX i]), hX i]
      refine nuDiag_row hx hsum hd' i (by norm_num) hkge ?_
      calc bVal (x i) * chiRatioBound (35 / 6) ≤ 1.117 * 1.0699 :=
            mul_le_mul hb2 hcr hcrn (by norm_num)
        _ ≤ 18 * 0.0665 := by norm_num
    · nlinarith [hs]
    · nlinarith [hs]
  · -- Row 5: `d ≤ .1176`, `.16 ≤ x ≤ 1.84`, `η = .055`, `c = .063`
    intro hR hdr hs
    have hd' : spread x ≤ 1.35 := by linarith
    refine isInverseMomentConstant_of hx hsum hd' (η := 0.055) (cinv := 0.063)
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_
    · intro i
      have hlo := (hR i).1
      have hhi := (hR i).2
      have hk6 : (6 : ℝ) ≤ kVal x i := by
        apply kVal_ge i
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ x i by linarith) (show (0 : ℝ) ≤ 1.84 - x i by
          linarith), hdr, hlo]
      have hcr : chiRatioBound 6 ≤ 1.055 := chiRatioBound_r5
      exact chi_row hx hsum hd' i (by norm_num) hk6 (by linarith)
    · intro i
      have hlo := (hR i).1
      have hhi := (hR i).2
      have hk6 : (6 : ℝ) ≤ kVal x i := by
        apply kVal_ge i
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ x i by linarith) (show (0 : ℝ) ≤ 1.84 - x i by
          linarith), hdr, hlo]
      by_cases hc : x i ≤ 1
      · have hb1 := bVal_le_one (hx i) hc
        have hcr : chiRatioBound 6 ≤ 1.055 := chiRatioBound_r5
        have hcrn : 0 ≤ chiRatioBound 6 := chiRatioBound_nonneg (by norm_num)
        refine nuDiag_row hx hsum hd' i (by norm_num) hk6 ?_
        calc bVal (x i) * chiRatioBound 6 ≤ 1 * 1.055 := mul_le_mul hb1 hcr hcrn (by norm_num)
          _ ≤ 18 * 0.063 := by norm_num
      · have hc1 : 1 < x i := not_le.mp hc
        have hk7 : (7 : ℝ) ≤ kVal x i := by
          apply kVal_ge i
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ x i by linarith) (show (0 : ℝ) ≤ 1.84 - x i by
            linarith), hdr, hc1]
        have hcr : chiRatioBound 7 ≤ 36 / 35 := chiRatioBound_r6
        have hcrn : 0 ≤ chiRatioBound 7 := chiRatioBound_nonneg (by norm_num)
        have hb2 : bVal (x i) ≤ 1.089 := by
          apply bVal_le (hx i)
          nlinarith [mul_nonneg (hx i) (show (0 : ℝ) ≤ 1.84 - x i by linarith), hhi]
        refine nuDiag_row hx hsum hd' i (by norm_num) hk7 ?_
        calc bVal (x i) * chiRatioBound 7 ≤ 1.089 * (36 / 35) :=
              mul_le_mul hb2 hcr hcrn (by norm_num)
          _ ≤ 18 * 0.063 := by norm_num
    · nlinarith [hs]
    · nlinarith [hs]
  · -- Row 6: `d ≤ .08`, `.307 ≤ x ≤ 1.693`, `η = .029`, `c = .063`, `m = 7`, `R ≤ 36/35`, `b ≤ 1.08`
    intro hR hdr hs
    have hd' : spread x ≤ 1.35 := by linarith
    have hcr : chiRatioBound 7 ≤ 36 / 35 := chiRatioBound_r6
    have hcrn : 0 ≤ chiRatioBound 7 := chiRatioBound_nonneg (by norm_num)
    refine isInverseMomentConstant_of hx hsum hd' (η := 0.029) (cinv := 0.063)
      (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_
    · intro i
      have hlo := (hR i).1
      have hhi := (hR i).2
      have hk7 : (7 : ℝ) ≤ kVal x i := by
        apply kVal_ge i
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ x i - 0.148 by linarith)
          (show (0 : ℝ) ≤ 2.652 - x i by linarith), hdr]
      exact chi_row hx hsum hd' i (by norm_num) hk7 (by linarith)
    · intro i
      have hlo := (hR i).1
      have hhi := (hR i).2
      have hk7 : (7 : ℝ) ≤ kVal x i := by
        apply kVal_ge i
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ x i - 0.148 by linarith)
          (show (0 : ℝ) ≤ 2.652 - x i by linarith), hdr]
      have hb2 : bVal (x i) ≤ 1.08 := by
        apply bVal_le (hx i)
        nlinarith [mul_nonneg (hx i) (show (0 : ℝ) ≤ 1.693 - x i by linarith), hhi]
      refine nuDiag_row hx hsum hd' i (by norm_num) hk7 ?_
      calc bVal (x i) * chiRatioBound 7 ≤ 1.08 * (36 / 35) :=
            mul_le_mul hb2 hcr hcrn (by norm_num)
        _ ≤ 18 * 0.063 := by norm_num
    · nlinarith [hs]
    · nlinarith [hs]

end HarmonicMap
