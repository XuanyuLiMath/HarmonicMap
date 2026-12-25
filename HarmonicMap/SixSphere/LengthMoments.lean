module

public import HarmonicMap.SixSphere.LengthVariance
public import HarmonicMap.SixSphere.InverseMoments

/-!
# II.C: the length of the first harmonic

`main.tex` lines 3447–3726. These statements are about seven numbers `x_i ≥ 0` with `∑ x_i = 7`; no
link is involved. `inverseMomentConstant_table` is the table after (E.IM) (II.C.1), and
`lengthVariance_le` is (E.V) (II.C.2). Used by II.4.1, II.5.3 and II.D.3.
-/

@[expose] public section

namespace HarmonicMap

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
  · -- Row 6: `d ≤ .08`, `.307 ≤ x ≤ 1.693`, `η = .029`, `c = .063`, `m = 7`, `R ≤ 36/35`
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
