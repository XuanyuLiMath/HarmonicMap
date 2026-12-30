module

public import HarmonicMap.SixSphere.InverseMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Inverse moments for the full stress variation

In `main.tex` III.1.16, lines 8285–8304, the two rows use the same
diagonal constant. In row I the bound at exponent six suffices below
the mean, while exponent seven applies to the larger axes.
-/

public section

namespace HarmonicMap

private theorem stress_inverse_seven {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hd : spread x ≤ 1.35) (i : Fin 7)
    (hX : x i ≤ 1.89) (hk : 7 ≤ kVal x i) :
    lengthNuDiag x i ≤ 18 * 0.063 * lengthGamma x i ^ 4 := by
  have hb : bVal (x i) ≤ 1.10 := by
    apply bVal_le (hx i)
    linarith only [hX, mul_nonneg (hx i) (sub_nonneg.mpr hX)]
  refine nuDiag_row hx hsum hd i (by norm_num) hk ?_
  exact (mul_le_mul hb chiRatioBound_r6 (chiRatioBound_nonneg (by norm_num))
    (by norm_num)).trans (by norm_num)

/-- Inverse-moment constant for row I of the full stress variation. -/
theorem self_stress_inverse_one {x : Fin 7 → ℝ} {s : ℝ} (hsum : ∑ i, x i = 7)
    (hs : 0.932 ≤ s) (hX : ∀ i, 0.16 ≤ x i ∧ x i ≤ 1.89) (hd : spread x ≤ 0.25) :
    IsInverseMomentConstant s x 0.078 := by
  have hx : ∀ i, 0 ≤ x i := fun i => le_trans (by norm_num) (hX i).1
  have hd' : spread x ≤ 1.35 := hd.trans (by norm_num)
  have hk (i) : 6 ≤ kVal x i := by
    apply kVal_ge i
    obtain ⟨hl, hu⟩ := hX i
    linarith only [hd, hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  refine isInverseMomentConstant_of hx hsum hd' (η := 0.055) (cinv := 0.063)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by linarith only [hs])
    (by linarith only [hs])
  · exact fun i => chi_row hx hsum hd' i (by norm_num) (hk i)
      (chiRatioBound_r5.trans (by norm_num))
  intro i
  rcases le_total (x i) 1 with h | h
  · refine nuDiag_row hx hsum hd' i (by norm_num) (hk i) ?_
    exact (mul_le_mul (bVal_le_one (hx i) h) chiRatioBound_r5
      (chiRatioBound_nonneg (by norm_num)) zero_le_one).trans (by norm_num)
  apply stress_inverse_seven hx hsum hd' i (hX i).2
  apply kVal_ge i
  have hu := (hX i).2
  linarith only [hd, hu, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

/-- Inverse-moment constant for row II of the full stress variation. -/
theorem self_stress_inverse_two {x : Fin 7 → ℝ} {s : ℝ} (hsum : ∑ i, x i = 7)
    (hs : 0.932 ≤ s) (hX : ∀ i, 0.307 ≤ x i ∧ x i ≤ 1.693) (hd : spread x ≤ 0.08) :
    IsInverseMomentConstant s x 0.074 := by
  have hx : ∀ i, 0 ≤ x i := fun i => le_trans (by norm_num) (hX i).1
  have hd' : spread x ≤ 1.35 := hd.trans (by norm_num)
  have hk (i) : 7 ≤ kVal x i := by
    apply kVal_ge i
    obtain ⟨hl, hu⟩ := hX i
    linarith only [hd, hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  refine isInverseMomentConstant_of hx hsum hd' (η := 0.029) (cinv := 0.063)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by linarith only [hs])
    (by linarith only [hs])
  · exact fun i => chi_row hx hsum hd' i (by norm_num) (hk i)
      (chiRatioBound_r6.trans (by norm_num))
  exact fun i => stress_inverse_seven hx hsum hd' i ((hX i).2.trans (by norm_num)) (hk i)

end HarmonicMap
