module

public import HarmonicMap.SixSphere.SelfPairSum

/-!
# Pair differences and the weighted first moment

III.3A.3, `main.tex` lines 11998–12007 and 12055–12098. Expand the
numerator of ρ over unordered pairs and rationalize the centered
moment T. Both identities also hold at zero variance.
-/

open Finset

public section

namespace HarmonicMap

/-- Express the numerator of ρ in terms of the first two weighted moments. -/
theorem self_re_rho (a δ : Fin 6 → ℝ) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    S * (∑ i, a i * δ i ^ 2) - T ^ 2 =
      ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2 := by
  intro S T
  rw [sq T]
  simp only [S, T, sum_mul_sum, ← sum_sub_distrib]
  rw [self_pair_sum _ (by intro i; ring)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Rationalization of T and its two-sided estimate in terms of v. -/
theorem self_re_t (a δ : Fin 6 → ℝ) {v y : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = y + δ i)
    (ha' : ∀ i, 0.75 < a i) (hl : 1.15 ≤ y) (hu : y ≤ 7 / 6)
    (hd : ∀ i, |δ i| < 0.587) :
    let T := ∑ i, a i * δ i
    T = (∑ i, δ i ^ 2 / (a i + Real.sqrt y)) ∧ 2.91 * v ≤ T ∧ T ≤ 3.85 * v := by
  intro T
  have hy := Real.sq_sqrt (show 0 ≤ y by linarith only [hl])
  have hs : 1.072 ≤ Real.sqrt y := by
    nlinarith only [hl, hy, Real.sqrt_nonneg y]
  have hs' : Real.sqrt y ≤ 1.0805 := by nlinarith only [hu, hy]
  have hpos (i) : 0 < a i + Real.sqrt y := by linarith only [hs, ha' i]
  have he : T = ∑ i, δ i ^ 2 / (a i + Real.sqrt y) := by
    calc
      T = ∑ i, (a i * δ i - Real.sqrt y * δ i) := by
        rw [sum_sub_distrib, ← mul_sum, hδ, mul_zero, sub_zero]
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [eq_div_iff (hpos i).ne']
        linear_combination δ i * (ha i - hy)
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    calc
      2.91 * v = ∑ i, 2.91 / 7 * δ i ^ 2 := by rw [← mul_sum, hv]; ring
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        have hi : a i ≤ 1.3245 := by nlinarith only [hu, (abs_lt.mp (hd i)).2, ha i]
        rw [le_div_iff₀ (hpos i)]
        have h : 2.91 / 7 * (a i + Real.sqrt y) ≤ 1 := by linarith only [hi, hs']
        linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (δ i))]
  · rw [he]
    calc
      _ ≤ ∑ i, 3.85 / 7 * δ i ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        rw [div_le_iff₀ (hpos i)]
        have h : 1 ≤ 3.85 / 7 * (a i + Real.sqrt y) := by linarith only [ha' i, hs]
        linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (δ i))]
      _ = 3.85 * v := by rw [← mul_sum, hv]; ring

end HarmonicMap
