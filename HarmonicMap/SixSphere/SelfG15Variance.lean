module

public import HarmonicMap.SixSphere.SelfStressVariance
import HarmonicMap.SixSphere.ReductionInputs
import HarmonicMap.SixSphere.LengthChebyshev

/-!
# Variance at the second localized center

III.1.23, `main.tex` lines 9645–9652. Keeping the spread in the upper
bound on the normalized inverse moment places the new center in
the interval [.90, 1].
-/

open scoped Real

public section

namespace HarmonicMap

private theorem g_fifteen_weight {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) {s : ℝ} (hs : 0 < s) (hd : spread x ≤ 0.226) :
    lengthWeight s x / √s ≤ 1 + spread x / 9 := by
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  have hΓ := lengthGamma_pos_lap hx hsum hd'
  rw [lengthWeight, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hs).ne']
  have hhi (i : Fin 7) : x i / (7 * lengthGamma x i) ≤
      (10 * x i - 1 + (x i - 1) ^ 2) / 63 := by
    have ht : 9 ≤ (8 + x i) * lengthGamma x i := by
      apply le_of_mul_le_mul_right _ (hΓ i)
      linarith only [lengthGamma_tangent hx hsum hd' i, sq_nonneg (lengthGamma x i - 1)]
    rw [div_le_iff₀ (mul_pos (by norm_num) (hΓ i))]
    linarith only [mul_le_mul_of_nonneg_left ht (hx i)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hhi i
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  push_cast at h
  unfold spread
  linarith only [h]

/-- Variance at the center used in (J10). -/
theorem self_g_fifteen_variance {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 1.754) {s : ℝ} (hs : 0 < s)
    (hd : spread x ≤ 0.226) :
    let G : ℝ := 0.672741
    let Lc := 62.5 * 0.4 * 0.57 * 1.82
    let W := 52.5 * (0.4 * 0.57 ^ 2) + 16 * G + 5.4 - 2 * 0.061047
    let r := (28 * G * lengthMean x + Lc * lengthWeight s x / √s) / (2 * W)
    lengthVariance x r ≤ 0.0136 * spread x := by
  intro G Lc W r
  have hd' : spread x ≤ 0.36 := hd.trans (by norm_num)
  have hμ := (lengthMean_bounds hx (fun i => (hX i).trans (by norm_num)) hsum).2
  have hlo := (self_stress_weight_bounds hx hsum hd' hs).1
  have hhi := g_fifteen_weight hx hsum hs hd
  have hr : 0.90 ≤ r ∧ r ≤ 1 := by
    dsimp only [r, W, Lc, G]
    simp only [mul_div_assoc _ (lengthWeight s x)]
    rw [le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
    constructor <;> linarith only [hlo, hhi, hμ, hd]
  exact self_seventh_variance hx hsum (fun i => (hX i).trans (by norm_num)) hd' r hr.1 hr.2

end HarmonicMap
