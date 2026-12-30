module

public import HarmonicMap.SixSphere.SelfSeventhVariance
import HarmonicMap.SixSphere.LengthChebyshev
import HarmonicMap.SixSphere.ReductionInputs

/-!
# Variance for the two stress variations

III.1.16, `main.tex` lines 8280–8293. The tangent bounds on the inverse
moments put both centers in the range of the seventh variance estimate.
-/

open MeasureTheory Metric
open scoped Real

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem stress_gamma_sum {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hΓ : ∀ i, 0 < lengthGamma x i) :
    ∑ i, x i * lengthGamma x i = 7 * lengthMean x := by
  have hi (i) : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
      (ξ : 𝔼) i ^ 2 / firstLength x ξ) (sphereMeasure 𝔼) := by
    by_contra hn
    have hp := hΓ i
    rw [lengthGamma, integral_undef hn, mul_zero] at hp
    exact lt_irrefl _ hp
  have h : (∑ i, x i * lengthGamma x i) =
      7 * ∑ i, ∫ ξ, x i * ((ξ : 𝔼) i ^ 2 / firstLength x ξ) ∂(sphereMeasure 𝔼) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [lengthGamma, integral_const_mul]; ring
  rw [h, ← integral_finsetSum _ (fun i _ => (hi i).const_mul (x i)), lengthMean]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  have hs : firstLength x ξ ^ 2 = ∑ i, x i * (ξ : 𝔼) i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _))
  simp only [← mul_div_assoc, ← Finset.sum_div, ← hs]
  by_cases hz : firstLength x ξ = 0
  · simp [hz]
  · rw [sq, mul_div_assoc, div_self hz, mul_one]

/-- The inverse moment bounds used to locate the mean-absorption radius. -/
theorem self_stress_weight_bounds {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hd : spread x ≤ 0.36) {s : ℝ} (hs : 0 < s) :
    2 - lengthMean x ≤ lengthWeight s x / √s ∧ lengthWeight s x / √s ≤ 1.04 := by
  have hd' : spread x ≤ 1.51 := by linarith only [hd]
  have hΓ := lengthGamma_pos_lap hx hsum hd'
  have hsumΓ := stress_gamma_sum hx hΓ
  rw [lengthWeight, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hs).ne']
  constructor
  · have hlo (i : Fin 7) : (2 * x i - x i * lengthGamma x i) / 7 ≤
        x i / (7 * lengthGamma x i) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) (hΓ i))]
      linarith only [mul_nonneg (hx i) (sq_nonneg (lengthGamma x i - 1))]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlo i
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hsumΓ] at h
    linarith only [h]
  · have hhi (i : Fin 7) : x i / (7 * lengthGamma x i) ≤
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
    unfold spread at hd
    linarith only [h, hd]

/-- Both stress centers lie between 0.90 and 1, including at zero spread. -/
theorem self_stress_variance {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 1.89) {s β τ c' : ℝ} (hs : 0 < s)
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ c' = 0.240975 ∧ spread x ≤ 0.25) ∨
            (β = 0.48 ∧ τ = 0.0475 ∧ c' = 0.3024 ∧ spread x ≤ 0.08)) :
    let G := 0.36 + β * (0.756 - 7 * τ)
    let Lc := 62.5 * β * 0.60 * 1.55
    let W := 52.5 * (β * 0.60 ^ 2) + 16 * G + 5.4 - 2 * c'
    let r := (28 * G * lengthMean x + Lc * lengthWeight s x / √s) / (2 * W)
    lengthVariance x r ≤ 0.0136 * spread x := by
  intro G Lc W r
  have hd : spread x ≤ 0.36 := by
    rcases hrow with ⟨-, -, -, hd⟩ | ⟨-, -, -, hd⟩ <;> linarith only [hd]
  have hμ := (lengthMean_bounds hx (fun i => (hX i).trans (by norm_num)) hsum).2
  obtain ⟨hlo, hhi⟩ := self_stress_weight_bounds hx hsum hd hs
  have hr : 0.90 ≤ r ∧ r ≤ 1 := by
    dsimp only [r, W, Lc, G]
    simp only [mul_div_assoc _ (lengthWeight s x)]
    rcases hrow with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;>
      rw [le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)] <;>
      constructor <;> linarith only [hlo, hhi, hμ]
  exact self_seventh_variance hx hsum (fun i => (hX i).trans (by norm_num)) hd r hr.1 hr.2

end HarmonicMap
