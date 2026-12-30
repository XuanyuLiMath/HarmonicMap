module

public import HarmonicMap.SixSphere.SelfEvenMean
public import HarmonicMap.Sphere.AxisIntegrability

/-!
# Variance on the interval of radii from 0.90 to 1

III.1.9, `main.tex` lines 6857–6860. Apply the polynomial certificate
of II.C.2 at radius 0.90. Its endpoint expansions use nonnegative linear
factors on `[0, 1/4]`, `[1/4, 1]` and `[1, 3/2]`. The bound at radius one
comes from (EM2).
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem seventh_cert_left {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate 0.90 (-0.8 + 0.035 * 0) 0.065 0.0021
      (0.0035 * 0) (931 / 302460 + (-0.006) * 0)
      (0.024 + (-0.017) * 0) 0 0.061 0 φ := by
  unfold lengthCertificate
  rcases le_total φ (1 / 4) with h2 | h2
  · have hv : 0 ≤ 1 - 4 * φ := by linarith only [h2]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      (655618795 * (1 - 4 * φ) ^ 14 +
        132403317800 * φ * (1 - 4 * φ) ^ 13 +
        5043415359588 * φ ^ 2 * (1 - 4 * φ) ^ 12 +
        96653902861744 * φ ^ 3 * (1 - 4 * φ) ^ 11 +
        1161491532772178 * φ ^ 4 * (1 - 4 * φ) ^ 10 +
        9597926879211600 * φ ^ 5 * (1 - 4 * φ) ^ 9 +
        57053792431609796 * φ ^ 6 * (1 - 4 * φ) ^ 8 +
        249169707025814656 * φ ^ 7 * (1 - 4 * φ) ^ 7 +
        804137984872015731 * φ ^ 8 * (1 - 4 * φ) ^ 6 +
        1906693405218857672 * φ ^ 9 * (1 - 4 * φ) ^ 5 +
        3270390161488510840 * φ ^ 10 * (1 - 4 * φ) ^ 4 +
        3963390439504312704 * φ ^ 11 * (1 - 4 * φ) ^ 3 +
        3295973176986494016 * φ ^ 12 * (1 - 4 * φ) ^ 2 +
        1797844981806051840 * φ ^ 13 * (1 - 4 * φ) +
        534549080199191040 * φ ^ 14)
        / 120984000000000 by positivity) ?_
    ring
  rcases le_total φ 1 with h3 | h3
  · have hu : 0 ≤ 4 * φ - 1 := by linarith only [h2]
    have hv : 0 ≤ 1 - φ := by linarith only [h3]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      (6599371360483840 * (1 - φ) ^ 14 +
        25804347868771840 * (4 * φ - 1) * (1 - φ) ^ 13 +
        101132970377392704 * (4 * φ - 1) ^ 2 * (1 - φ) ^ 12 +
        281897539479189120 * (4 * φ - 1) ^ 3 * (1 - φ) ^ 11 +
        470559809476095096 * (4 * φ - 1) ^ 4 * (1 - φ) ^ 10 +
        492239428292153304 * (4 * φ - 1) ^ 5 * (1 - φ) ^ 9 +
        336762480886444875 * (4 * φ - 1) ^ 6 * (1 - φ) ^ 8 +
        152981553139129272 * (4 * φ - 1) ^ 7 * (1 - φ) ^ 7 +
        45577938628770120 * (4 * φ - 1) ^ 8 * (1 - φ) ^ 6 +
        8556793096985824 * (4 * φ - 1) ^ 9 * (1 - φ) ^ 5 +
        936571744587376 * (4 * φ - 1) ^ 10 * (1 - φ) ^ 4 +
        51927094743600 * (4 * φ - 1) ^ 11 * (1 - φ) ^ 3 +
        1160131424904 * (4 * φ - 1) ^ 12 * (1 - φ) ^ 2)
        / 7143984216000000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith only [h3]
  have hv : 0 ≤ 3 - 2 * φ := by linarith only [h1]
  refine le_of_le_of_eq (show (0 : ℝ) ≤
    (10441182824136 * (φ - 1) ^ 2 * (3 - 2 * φ) ^ 12 +
      261866028734640 * (φ - 1) ^ 3 * (3 - 2 * φ) ^ 11 +
      2881458727157776 * (φ - 1) ^ 4 * (3 - 2 * φ) ^ 10 +
      18243424583610592 * (φ - 1) ^ 5 * (3 - 2 * φ) ^ 9 +
      73857703458226440 * (φ - 1) ^ 6 * (3 - 2 * φ) ^ 8 +
      207422368037608664 * (φ - 1) ^ 7 * (3 - 2 * φ) ^ 7 +
      471678825498273035 * (φ - 1) ^ 8 * (3 - 2 * φ) ^ 6 +
      1106125868889163572 * (φ - 1) ^ 9 * (3 - 2 * φ) ^ 5 +
      2692415926186108124 * (φ - 1) ^ 10 * (3 - 2 * φ) ^ 4 +
      5259161853779478560 * (φ - 1) ^ 11 * (3 - 2 * φ) ^ 3 +
      6799396924682838864 * (φ - 1) ^ 12 * (3 - 2 * φ) ^ 2 +
      5049552860407593280 * (φ - 1) ^ 13 * (3 - 2 * φ) +
      1630793601637572160 * (φ - 1) ^ 14)
      / 120984000000000 by positivity) ?_
  ring

private theorem seventh_cert_right {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate 0.90 (-0.8 + 0.035 * 0.36) 0.065 0.0021
      (0.0035 * 0.36) (931 / 302460 + (-0.006) * 0.36)
      (0.024 + (-0.017) * 0.36) 0 0.061 0.36 φ := by
  unfold lengthCertificate
  rcases le_total φ (1 / 4) with h2 | h2
  · have hv : 0 ≤ 1 - 4 * φ := by linarith only [h2]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      (179390256264661 * (1 - 4 * φ) ^ 14 +
        12400393570867016 * φ * (1 - 4 * φ) ^ 13 +
        361052126189318616 * φ ^ 2 * (1 - 4 * φ) ^ 12 +
        6145547602302000256 * φ ^ 3 * (1 - 4 * φ) ^ 11 +
        69626174062346031416 * φ ^ 4 * (1 - 4 * φ) ^ 10 +
        560379480743124289728 * φ ^ 5 * (1 - 4 * φ) ^ 9 +
        3318380820854113254368 * φ ^ 6 * (1 - 4 * φ) ^ 8 +
        14717621705859124845568 * φ ^ 7 * (1 - 4 * φ) ^ 7 +
        49180931626504515437688 * φ ^ 8 * (1 - 4 * φ) ^ 6 +
        123360056118496271067968 * φ ^ 9 * (1 - 4 * φ) ^ 5 +
        229174752811045700652736 * φ ^ 10 * (1 - 4 * φ) ^ 4 +
        307405843493859878255616 * φ ^ 11 * (1 - 4 * φ) ^ 3 +
        284367765847459636578816 * φ ^ 12 * (1 - 4 * φ) ^ 2 +
        165208710942134047789056 * φ ^ 13 * (1 - 4 * φ) +
        46548624134219362799616 * φ ^ 14)
        / 3024600000000000000 by positivity) ?_
    ring
  rcases le_total φ 1 with h3 | h3
  · have hu : 0 ≤ 4 * φ - 1 := by linarith only [h2]
    have hv : 0 ≤ 1 - φ := by linarith only [h3]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      (574674372027399540736 * (1 - φ) ^ 14 +
        1926600062378628837376 * (4 * φ - 1) * (1 - φ) ^ 13 +
        4346851383924331854336 * (4 * φ - 1) ^ 2 * (1 - φ) ^ 12 +
        8600268661579073012736 * (4 * φ - 1) ^ 3 * (1 - φ) ^ 11 +
        12644088190270508619456 * (4 * φ - 1) ^ 4 * (1 - φ) ^ 10 +
        12632289821854527073728 * (4 * φ - 1) ^ 5 * (1 - φ) ^ 9 +
        8475059674075766805048 * (4 * φ - 1) ^ 6 * (1 - φ) ^ 8 +
        3807216083392696590528 * (4 * φ - 1) ^ 7 * (1 - φ) ^ 7 +
        1123524024679405888128 * (4 * φ - 1) ^ 8 * (1 - φ) ^ 6 +
        208427655088970020288 * (4 * φ - 1) ^ 9 * (1 - φ) ^ 5 +
        22363606850828954536 * (4 * φ - 1) ^ 10 * (1 - φ) ^ 4 +
        1191270538125564576 * (4 * φ - 1) ^ 11 * (1 - φ) ^ 3 +
        25311734183348136 * (4 * φ - 1) ^ 12 * (1 - φ) ^ 2 +
        207288714206136 * (4 * φ - 1) ^ 13 * (1 - φ) +
        13800482262381 * (4 * φ - 1) ^ 14)
        / 178599605400000000000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith only [h3]
  have hv : 0 ≤ 3 - 2 * φ := by linarith only [h1]
  refine le_of_le_of_eq (show (0 : ℝ) ≤
    (1117839063252861 * (3 - 2 * φ) ^ 14 +
      46569027668234508 * (φ - 1) * (3 - 2 * φ) ^ 13 +
      1115537309317958004 * (φ - 1) ^ 2 * (3 - 2 * φ) ^ 12 +
      15757983409725104832 * (φ - 1) ^ 3 * (3 - 2 * φ) ^ 11 +
      137239548450593462776 * (φ - 1) ^ 4 * (3 - 2 * φ) ^ 10 +
      775089610998237995104 * (φ - 1) ^ 5 * (3 - 2 * φ) ^ 9 +
      2944389114206439714912 * (φ - 1) ^ 6 * (3 - 2 * φ) ^ 8 +
      7807024401634742968256 * (φ - 1) ^ 7 * (3 - 2 * φ) ^ 7 +
      15827686096722976622648 * (φ - 1) ^ 8 * (3 - 2 * φ) ^ 6 +
      30512609939899789829664 * (φ - 1) ^ 9 * (3 - 2 * φ) ^ 5 +
      64672594058333790829664 * (φ - 1) ^ 10 * (3 - 2 * φ) ^ 4 +
      122126036782348793844992 * (φ - 1) ^ 11 * (3 - 2 * φ) ^ 3 +
      158957420571686789076096 * (φ - 1) ^ 12 * (3 - 2 * φ) ^ 2 +
      119683329422461616992768 * (φ - 1) ^ 13 * (3 - 2 * φ) +
      39129939664433727322624 * (φ - 1) ^ 14)
      / 3024600000000000000 by positivity) ?_
  ring

private theorem seventh_cert {d φ : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.36)
    (h0 : 0 ≤ φ) (h1 : φ ≤ 3 / 2) :
    0 ≤ lengthCertificate 0.90 (-0.8 + 0.035 * d) 0.065 0.0021
      (0.0035 * d) (931 / 302460 + (-0.006) * d)
      (0.024 + (-0.017) * d) 0 0.061 d φ :=
  lengthCertificate_nonneg_of_endpoints (d0 := 0) (d1 := 0.36) (by norm_num) (by norm_num)
    (by norm_num) hd hd' (seventh_cert_left h0 h1) (seventh_cert_right h0 h1)

private theorem seventh_integral {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 2.19) (hd : spread x ≤ 0.36) :
    (∫ ξ, (firstLength x ξ ^ 2 - 2 * 0.90 * firstLength x ξ - (-0.8 + 0.035 * spread x)) ^ 2
      ∂(sphereMeasure 𝔼)) ≤ 0.0136 * spread x := by
  have hdnn := spread_nonneg x
  have hp1 : ∀ i, -1 ≤ x i - 1 := fun i => by linarith only [hx i]
  have hb : ∀ i, x i - 1 ≤ 1.19 := fun i => by linarith only [hX i]
  obtain ⟨-, hA3u, hA4u⟩ := power_sums_bounds hp1 hb
  have hsp : ∑ i, (x i - 1) ^ 2 = 7 * spread x := by unfold spread; field_simp
  have hxa : ∀ i, x i ≤ (3 / 2) ^ 2 := fun i => by linarith only [hX i]
  rw [hsp] at hA3u hA4u
  have h2 := mul_nonneg hdnn (sub_nonneg.mpr hd)
  refine le_trans (integral_sq_le_of_lengthCertificate hx hsum (a := 3 / 2) (by norm_num) hxa
    (ε := 0.065) (lam := 0.0021) (by norm_num) (by norm_num)
    (fun φ hφ0 hφa => seventh_cert hdnn hd hφ0 hφa)) ?_
  rw [hsp]
  ring_nf at hA3u hA4u h2 ⊢
  linarith only [hA3u, hA4u, hdnn, h2]

private theorem seventh_centered (x : Fin 7 → ℝ) :
    ∃ c : ℝ, (∫ ξ, (firstLength x ξ ^ 2 - 2 * 1 * firstLength x ξ - c) ^ 2
      ∂(sphereMeasure 𝔼)) = lengthVariance x 1 := by
  let Y := fun ξ : sphere (0 : 𝔼) 1 => (firstLength x ξ - 1) ^ 2
  let m := ∫ ξ, Y ξ ∂(sphereMeasure 𝔼)
  have hY : Continuous Y := ((continuous_firstLength x).sub continuous_const).pow 2
  have hi : Integrable Y (sphereMeasure 𝔼) := integrable_sphere_of_continuous 6 _ hY
  have hi2 : Integrable (fun ξ => Y ξ ^ 2) (sphereMeasure 𝔼) :=
    integrable_sphere_of_continuous 6 _ (hY.pow 2)
  refine ⟨m - 1, ?_⟩
  have h (ξ : sphere (0 : 𝔼) 1) :
      (firstLength x ξ ^ 2 - 2 * 1 * firstLength x ξ - (m - 1)) ^ 2 =
        Y ξ ^ 2 - 2 * m * Y ξ + m ^ 2 := by unfold Y; ring
  simp_rw [h]
  have hi3 : Integrable (fun ξ => Y ξ ^ 2 - 2 * m * Y ξ) (sphereMeasure 𝔼) :=
    hi2.sub (hi.const_mul (2 * m))
  rw [integral_add hi3 (integrable_const _),
    integral_sub hi2 (hi.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  change _ = (∫ ξ, Y ξ ^ 2 ∂(sphereMeasure 𝔼)) - m ^ 2
  unfold m
  ring

/-- The variance estimate used in the seventh comparison, including zero spread. -/
theorem self_seventh_variance {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 2.19) (hd : spread x ≤ 0.36)
    (r : ℝ) (hr : 0.90 ≤ r) (hr' : r ≤ 1) :
    lengthVariance x r ≤ 0.0136 * spread x := by
  let θ := 10 * r - 9
  have hθ0 : 0 ≤ θ := by unfold θ; linarith only [hr]
  have hθ1 : θ ≤ 1 := by unfold θ; linarith only [hr']
  have hreq : r = (1 - θ) * 0.90 + θ * 1 := by unfold θ; ring
  obtain ⟨c, hc⟩ := seventh_centered x
  have hi := lengthVariance_le_interpolate x (c0 := -0.8 + 0.035 * spread x)
    (c1 := c) hθ0 hθ1 hreq
  rw [hc] at hi
  have hl := seventh_integral hx hsum hX hd
  have hu := self_lengthVariance_one_le_small hx hsum (hd.trans (by norm_num))
  linarith only [hi, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hθ1),
    mul_le_mul_of_nonneg_left hu hθ0, mul_nonneg hθ0 (spread_nonneg x)]

end HarmonicMap
