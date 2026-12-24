module

public import HarmonicMap.SixSphere.LengthVarianceRegimes

/-!
# II.C.2: the variance of the length

`main.tex` lines 3573–3726, (E.V): the four bounds for `Var((φ - r)²)`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- **II.C.2, (E.V)** (`main.tex` lines 3573–3585): the variance of `(φ - r)²`. -/
theorem lengthVariance_le {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hX : ∀ i, x i ≤ 2.6) (hd : spread x ≤ 1.35) :
    (∀ r, 0.85 ≤ r → r ≤ 1 → lengthVariance x r ≤ 0.018 * spread x) ∧
    (∀ r, 0.85 ≤ r → r ≤ 1 → spread x ≤ 0.20 → lengthVariance x r ≤ 0.017 * spread x) ∧
    (∀ r, 0.90 ≤ r → r ≤ 1 → spread x ≤ 0.1176 → lengthVariance x r ≤ 0.0136 * spread x) ∧
    (spread x ≤ 0.1176 → lengthVariance x 1 ≤ 0.0126 * spread x) := by
  have hdnn : 0 ≤ spread x := by unfold spread; positivity
  have hd27 : spread x ≤ 27 / 20 := by linarith [hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr0 hr1
    set θ := (20 * r - 17) / 3 with hθ
    have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [hr0]
    have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [hr1]
    have h1θ : 0 ≤ 1 - θ := by linarith
    have hreq : r = (1 - θ) * (17 / 20) + θ * 1 := by rw [hθ]; ring
    rcases le_total (spread x) (1 / 5) with hc | hc
    · obtain ⟨hI1, hI2⟩ := length_integrals_small hx hsum hc
      have hD4 := lengthVariance_le_interpolate x (r0 := 17 / 20) (r1 := 1)
        (c0 := -7 / 10 + 0 * spread x) (c1 := -1 + 0 * spread x) hθ0 hθ1 hreq
      have s1 := mul_le_mul_of_nonneg_left hI2 h1θ
      have s2 := mul_le_mul_of_nonneg_left hI1 hθ0
      have s3 : (1 - θ) * (0.0141 * spread x) + θ * (0.0126 * spread x) ≤ 0.018 * spread x := by
        nlinarith [mul_nonneg hθ0 hdnn, hdnn]
      linarith [hD4, s1, s2, s3]
    · obtain ⟨hI1, hI2⟩ := length_integrals_large hx hsum hX hc hd27
      have hD4 := lengthVariance_le_interpolate x (r0 := 17 / 20) (r1 := 1)
        (c0 := -7 / 10 + 51 / 2000 * spread x) (c1 := -1 + 3 / 50 * spread x) hθ0 hθ1 hreq
      have s1 := mul_le_mul_of_nonneg_left hI2 h1θ
      have s2 := mul_le_mul_of_nonneg_left hI1 hθ0
      have s3 : (1 - θ) * (0.018 * spread x) + θ * (0.018 * spread x) ≤ 0.018 * spread x := by
        nlinarith [mul_nonneg hθ0 hdnn, hdnn]
      linarith [hD4, s1, s2, s3]
  · intro r hr0 hr1 hd20
    have hc : spread x ≤ 1 / 5 := by linarith [hd20]
    set θ := (20 * r - 17) / 3 with hθ
    have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [hr0]
    have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [hr1]
    have h1θ : 0 ≤ 1 - θ := by linarith
    have hreq : r = (1 - θ) * (17 / 20) + θ * 1 := by rw [hθ]; ring
    obtain ⟨hI1, hI2⟩ := length_integrals_small hx hsum hc
    have hD4 := lengthVariance_le_interpolate x (r0 := 17 / 20) (r1 := 1)
      (c0 := -7 / 10 + 0 * spread x) (c1 := -1 + 0 * spread x) hθ0 hθ1 hreq
    have s1 := mul_le_mul_of_nonneg_left hI2 h1θ
    have s2 := mul_le_mul_of_nonneg_left hI1 hθ0
    have s3 : (1 - θ) * (0.0141 * spread x) + θ * (0.0126 * spread x) ≤ 0.017 * spread x := by
      nlinarith [mul_nonneg hθ0 hdnn, hdnn]
    linarith [hD4, s1, s2, s3]
  · intro r hr0 hr1 hd1176
    have hc : spread x ≤ 1 / 5 := by linarith [hd1176]
    set θ := (20 * r - 17) / 3 with hθ
    have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [hr0]
    have hθ13 : 1 / 3 ≤ θ := by rw [hθ]; linarith [hr0]
    have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [hr1]
    have h1θ : 0 ≤ 1 - θ := by linarith
    have hreq : r = (1 - θ) * (17 / 20) + θ * 1 := by rw [hθ]; ring
    obtain ⟨hI1, hI2⟩ := length_integrals_small hx hsum hc
    have hD4 := lengthVariance_le_interpolate x (r0 := 17 / 20) (r1 := 1)
      (c0 := -7 / 10 + 0 * spread x) (c1 := -1 + 0 * spread x) hθ0 hθ1 hreq
    have s1 := mul_le_mul_of_nonneg_left hI2 h1θ
    have s2 := mul_le_mul_of_nonneg_left hI1 hθ0
    have s3 : (1 - θ) * (0.0141 * spread x) + θ * (0.0126 * spread x) ≤ 0.0136 * spread x := by
      nlinarith [mul_nonneg (sub_nonneg.2 hθ13) hdnn, hdnn]
    linarith [hD4, s1, s2, s3]
  · intro hd1176
    have hc : spread x ≤ 1 / 5 := by linarith [hd1176]
    obtain ⟨hI1, hI2⟩ := length_integrals_small hx hsum hc
    have hD4 := lengthVariance_le_interpolate x (r := 1) (θ := 1) (r0 := 17 / 20) (r1 := 1)
      (c0 := -7 / 10 + 0 * spread x) (c1 := -1 + 0 * spread x) (by norm_num) (by norm_num) (by ring)
    linarith [hD4, hI1]

end HarmonicMap
