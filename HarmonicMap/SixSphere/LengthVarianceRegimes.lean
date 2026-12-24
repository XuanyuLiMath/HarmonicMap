module

public import HarmonicMap.SixSphere.LengthVarianceConvex

/-!
# The variance integrals at the two radii

`main.tex` lines 3706–3726: the bounds at the radii `17/20` and `1` for small and for large
spread.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The two variance integrals at small spread (`main.tex` lines 3706–3726). -/
theorem length_integrals_small {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1 / 5) :
    (∫ ξ, (firstLength x ξ ^ 2 - 2 * 1 * firstLength x ξ - (-1 + 0 * spread x)) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) ≤ 0.0126 * spread x) ∧
    (∫ ξ, (firstLength x ξ ^ 2 - 2 * (17 / 20) * firstLength x ξ - (-7 / 10 + 0 * spread x)) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) ≤ 0.0141 * spread x) := by
  have hdnn : 0 ≤ spread x := by unfold spread; positivity
  have hp1 : ∀ i, -1 ≤ x i - 1 := fun i => by linarith [hx i]
  have hb : ∀ i, x i - 1 ≤ 11 / 10 := fun i => by
    nlinarith [sub_one_sq_le_six_mul_spread hsum i, hd, hp1 i]
  obtain ⟨hA3l, hA3u, hA4u⟩ := power_sums_bounds hp1 hb
  have hsp : ∑ i, (x i - 1) ^ 2 = 7 * spread x := by unfold spread; field_simp
  have hd2 : spread x ^ 2 ≤ spread x / 5 := by nlinarith [mul_nonneg hdnn (sub_nonneg.2 hd)]
  have hxa : ∀ i, x i ≤ (3 / 2) ^ 2 := fun i => by nlinarith [hb i]
  rw [hsp] at hA3l hA3u hA4u
  refine ⟨?_, ?_⟩
  · refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 3 / 2) (by norm_num) hxa
      (ε := 1 / 8) (lam := 567 / 50000) (by norm_num) (by norm_num)
      (fun φ hφ0 hφa => lengthCertificate_one_small hdnn hd hφ0 hφa)) ?_
    rw [hsp]
    ring_nf at hA3l hA3u hA4u hd2 ⊢
    linarith [hA3l, hA3u, hA4u, hd2, hdnn, sq_nonneg (spread x)]
  · refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 3 / 2) (by norm_num) hxa
      (ε := 1 / 20) (lam := 441 / 500000) (by norm_num) (by norm_num)
      (fun φ hφ0 hφa => lengthCertificate_low_small hdnn hd hφ0 hφa)) ?_
    rw [hsp]
    ring_nf at hA3l hA3u hA4u hd2 ⊢
    linarith [hA3l, hA3u, hA4u, hd2, hdnn, sq_nonneg (spread x)]

/-- The two variance integrals at large spread (`main.tex` lines 3706–3726). -/
theorem length_integrals_large {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hX : ∀ i, x i ≤ 2.6) (hd0 : 1 / 5 ≤ spread x) (hd1 : spread x ≤ 27 / 20) :
    (∫ ξ, (firstLength x ξ ^ 2 - 2 * 1 * firstLength x ξ - (-1 + 3 / 50 * spread x)) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) ≤ 0.018 * spread x) ∧
    (∫ ξ, (firstLength x ξ ^ 2 - 2 * (17 / 20) * firstLength x ξ
          - (-7 / 10 + 51 / 2000 * spread x)) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) ≤ 0.018 * spread x) := by
  have hdnn : 0 ≤ spread x := le_trans (by norm_num) hd0
  have hp1 : ∀ i, -1 ≤ x i - 1 := fun i => by linarith [hx i]
  have hb : ∀ i, x i - 1 ≤ 8 / 5 := fun i => by have := hX i; norm_num at this; linarith
  obtain ⟨hA3l, hA3u, hA4u⟩ := power_sums_bounds hp1 hb
  have hsp : ∑ i, (x i - 1) ^ 2 = 7 * spread x := by unfold spread; field_simp
  have hxa : ∀ i, x i ≤ (13 / 8) ^ 2 := fun i => by have := hX i; norm_num at this ⊢; linarith
  rw [hsp] at hA3l hA3u hA4u
  refine ⟨?_, ?_⟩
  · refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 13 / 8) (by norm_num) hxa
      (ε := 1 / 9) (lam := 1 / 125) (by norm_num) (by norm_num)
      (fun φ hφ0 hφa => lengthCertificate_one_large hd0 hd1 hφ0 hφa)) ?_
    rw [hsp]
    ring_nf at hA3l hA3u hA4u ⊢
    linarith [hA3l, hA3u, hA4u, hdnn, sq_nonneg (spread x)]
  · refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 13 / 8) (by norm_num) hxa
      (ε := 1 / 16) (lam := 7 / 5000) (by norm_num) (by norm_num)
      (fun φ hφ0 hφa => lengthCertificate_low_large hd0 hd1 hφ0 hφa)) ?_
    rw [hsp]
    ring_nf at hA3l hA3u hA4u ⊢
    linarith [hA3l, hA3u, hA4u, hdnn, sq_nonneg (spread x)]

end HarmonicMap
