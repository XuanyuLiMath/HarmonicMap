module

public import HarmonicMap.SixSphere.LengthVarianceConvex
public import HarmonicMap.SixSphere.SelfLengthVarianceCertificates

/-!
# Variance estimates for III.1.8

The last row of the variance table in III.1.6 (`main.tex` lines 5601–5614)
gives the estimates used in III.1.8 (lines 6166–6172) by interpolation.
Here we use the polynomial method of II.C.2 directly at radii `0.82` and `1`.
Interpolation yields the stronger bound `0.022 d` throughout the interval.
The estimate at `1` also applies to the centered even mean.
-/

open MeasureTheory

public section

namespace HarmonicMap

private theorem self_length_integrals {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hX : ∀ i, x i ≤ 2.963) (hd : spread x ≤ 1.51) :
    (∫ ξ, (firstLength x ξ ^ 2 - 2 * 0.82 * firstLength x ξ - (-0.64 + 0.02 * spread x)) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) ≤ 0.022 * spread x) ∧
    (∫ ξ, (firstLength x ξ ^ 2 - 2 * 1 * firstLength x ξ - (-1 + 0.055 * spread x)) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) ≤ 0.0188 * spread x) := by
  have hdnn : 0 ≤ spread x := by unfold spread; positivity
  have hp1 : ∀ i, -1 ≤ x i - 1 := fun i => by linarith only [hx i]
  have hb : ∀ i, x i - 1 ≤ 1.963 := fun i => by linarith only [hX i]
  obtain ⟨_, hA3u, hA4u⟩ := power_sums_bounds hp1 hb
  have hsp : ∑ i, (x i - 1) ^ 2 = 7 * spread x := by unfold spread; field_simp
  have hxa : ∀ i, x i ≤ (7 / 4) ^ 2 := fun i => by linarith only [hX i]
  rw [hsp] at hA3u hA4u
  have h2 := mul_nonneg hdnn (sub_nonneg.mpr hd)
  ring_nf at hA3u hA4u h2
  constructor
  · refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 7 / 4) (by norm_num) hxa
      (ε := 0.04) (lam := 0.000525) (by norm_num) (by norm_num)
      (fun φ hφ0 hφa => self_variance_cert_low hdnn hd hφ0 hφa)) ?_
    rw [hsp]
    ring_nf
    linarith only [hA3u, hA4u, hdnn, h2]
  · rcases le_total (spread x) 0.75 with hm | hm
    · refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 7 / 4) (by norm_num) hxa
        (ε := 0.09) (lam := 0.0072) (by norm_num) (by norm_num)
        (fun φ hφ0 hφa => self_variance_cert_one_first hdnn hm hφ0 hφa)) ?_
      rw [hsp]
      ring_nf
      linarith only [hA3u, hA4u, hdnn, sq_nonneg (spread x)]
    · refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 7 / 4) (by norm_num) hxa
        (ε := 0.11) (lam := 0.0057) (by norm_num) (by norm_num)
        (fun φ hφ0 hφa => self_variance_cert_one_second hm hd hφ0 hφa)) ?_
      rw [hsp]
      ring_nf
      linarith only [hA3u, hA4u, hdnn, h2]

/-- The two variance bounds of III.1.8 and the endpoint bound of III.1.6. -/
theorem self_lengthVariance_le {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hX : ∀ i, x i ≤ 2.963) (hd : spread x ≤ 1.51) :
    (∀ r, 0.82 ≤ r → r ≤ 1 → lengthVariance x r ≤ 0.024 * spread x) ∧
    (∀ r, 0.845 ≤ r → r ≤ 1 → lengthVariance x r ≤ 0.022 * spread x) ∧
    lengthVariance x 1 ≤ 0.0188 * spread x := by
  obtain ⟨hL, hR⟩ := self_length_integrals hx hsum hX hd
  have hdnn : 0 ≤ spread x := by unfold spread; positivity
  have hi : ∀ r, 0.82 ≤ r → r ≤ 1 → lengthVariance x r ≤ 0.022 * spread x := by
    intro r hr hr'
    let θ := (r - 0.82) / 0.18
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hr) (by norm_num)
    have hθ1 : θ ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.18)).mpr
      (by linarith only [hr'])
    have hrq : r = (1 - θ) * 0.82 + θ * 1 := by dsimp [θ]; ring
    have hint := lengthVariance_le_interpolate x (r0 := 0.82) (r1 := 1)
      (c0 := -0.64 + 0.02 * spread x) (c1 := -1 + 0.055 * spread x) hθ0 hθ1 hrq
    have hl := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hθ1)
    have hu := mul_le_mul_of_nonneg_left hR hθ0
    linarith only [hint, hl, hu, mul_nonneg hθ0 hdnn]
  refine ⟨fun r hr hr' => ?_, fun r hr hr' => hi r (by linarith only [hr]) hr', ?_⟩
  · linarith only [hi r hr hr', hdnn]
  · have h := lengthVariance_le_interpolate x (r := 1) (θ := 1) (r0 := 0.82) (r1 := 1)
      (c0 := -0.64 + 0.02 * spread x) (c1 := -1 + 0.055 * spread x)
      (by norm_num) (by norm_num) (by ring)
    linarith only [h, hR]

end HarmonicMap
