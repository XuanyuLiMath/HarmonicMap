module

public import HarmonicMap.SixSphere.AngularInverse
public import HarmonicMap.SixSphere.SelfLengthVariance

/-!
# Centered even mean in III.1.6

For (EM2) in `main.tex` lines 5815–5843, apply the angular estimate to the
variance at radius one. For spread at most `0.40`, the bound on each axis
improves to `2.6` by the sum constraint. The sharper endpoint estimate then
follows from the polynomial method of II.C.2, using Bernstein expansions on
`[0, 1/2]`, `[1/2, 1]` and `[1, 7/4]`.
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

private theorem variance_centered_left {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 7 / 4) :
    0 ≤ lengthCertificate 1 (-1 + 0.04 * 0) 0.07 0.0072
      (0.0088 * 0) (603 / 57245 + (-0.0054) * 0)
      (0 + (-0.017) * 0) (-0.015) 0.058 0 φ := by
  unfold lengthCertificate
  rcases le_total φ (1 / 2) with h2 | h2
  · have hv : 0 ≤ 1 - 2 * φ := by linarith only [h2]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (21688775577 * (1 - 2 * φ) ^ 14 + 717241912156 * φ * (1 - 2 * φ) ^ 13 +
          9797819750755 * φ ^ 2 * (1 - 2 * φ) ^ 12 + 79348276501672 * φ ^ 3 * (1 - 2 * φ) ^ 11 +
          429791562788717 * φ ^ 4 * (1 - 2 * φ) ^ 10 + 1639627958635588 * φ ^ 5 * (1 - 2 * φ) ^ 9 +
          4480354543157081 * φ ^ 6 * (1 - 2 * φ) ^ 8 + 8681499473716752 * φ ^ 7 * (1 - 2 * φ) ^ 7 +
          11507068313936734 * φ ^ 8 * (1 - 2 * φ) ^ 6 +
          9721792694552808 * φ ^ 9 * (1 - 2 * φ) ^ 5 +
          4573066583911328 * φ ^ 10 * (1 - 2 * φ) ^ 4 +
          1027146824636288 * φ ^ 11 * (1 - 2 * φ) ^ 3 +
          579139855069184 * φ ^ 12 * (1 - 2 * φ) ^ 2 + 651878305628160 * φ ^ 13 * (1 - 2 * φ) +
          222770408194048 * φ ^ 14)
          / 80143000000000 by positivity) ?_
    ring
  rcases le_total φ 1 with h3 | h3
  · have hu : 0 ≤ 2 * φ - 1 := by linarith only [h2]
    have hv : 0 ≤ 1 - φ := by linarith only [h3]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (222770408194048 * (1 - φ) ^ 14 + 2466907409088512 * (2 * φ - 1) * (1 - φ) ^ 13 +
          12376829027561472 * (2 * φ - 1) ^ 2 * (1 - φ) ^ 12 +
          36164452179830912 * (2 * φ - 1) ^ 3 * (1 - φ) ^ 11 +
          68053665140066592 * (2 * φ - 1) ^ 4 * (1 - φ) ^ 10 +
          86819934585134808 * (2 * φ - 1) ^ 5 * (1 - φ) ^ 9 +
          77006088996514006 * (2 * φ - 1) ^ 6 * (1 - φ) ^ 8 +
          47803681652104256 * (2 * φ - 1) ^ 7 * (1 - φ) ^ 7 +
          20560923747075921 * (2 * φ - 1) ^ 8 * (1 - φ) ^ 6 +
          5949645658583906 * (2 * φ - 1) ^ 9 * (1 - φ) ^ 5 +
          1093339627555812 * (2 * φ - 1) ^ 10 * (1 - φ) ^ 4 +
          114152201945880 * (2 * φ - 1) ^ 11 * (1 - φ) ^ 3 +
          5178428496000 * (2 * φ - 1) ^ 12 * (1 - φ) ^ 2)
          / 80143000000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith only [h3]
  have hv : 0 ≤ 7 - 4 * φ := by linarith only [h1]
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (575380944000 * (φ - 1) ^ 2 * (7 - 4 * φ) ^ 12 +
        30994979298040 * (φ - 1) ^ 3 * (7 - 4 * φ) ^ 11 +
        705273119940212 * (φ - 1) ^ 4 * (7 - 4 * φ) ^ 10 +
        8789796559049482 * (φ - 1) ^ 5 * (7 - 4 * φ) ^ 9 +
        68436875683782669 * (φ - 1) ^ 6 * (7 - 4 * φ) ^ 8 +
        460496511611103408 * (φ - 1) ^ 7 * (7 - 4 * φ) ^ 7 +
        4434407506062687846 * (φ - 1) ^ 8 * (7 - 4 * φ) ^ 6 +
        45465169044600899616 * (φ - 1) ^ 9 * (7 - 4 * φ) ^ 5 +
        328979654874825937368 * (φ - 1) ^ 10 * (7 - 4 * φ) ^ 4 +
        1527282610463270194176 * (φ - 1) ^ 11 * (7 - 4 * φ) ^ 3 +
        4382769417320138282272 * (φ - 1) ^ 12 * (7 - 4 * φ) ^ 2 +
        7124899673835958482944 * (φ - 1) ^ 13 * (7 - 4 * φ) +
        5040562672721323038592 * (φ - 1) ^ 14)
        / 4732364007000000000 by positivity) ?_
  ring

private theorem variance_centered_right {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 7 / 4) :
    0 ≤ lengthCertificate 1 (-1 + 0.04 * 0.40) 0.07 0.0072
      (0.0088 * 0.40) (603 / 57245 + (-0.0054) * 0.40)
      (0 + (-0.017) * 0.40) (-0.015) 0.058 0.40 φ := by
  unfold lengthCertificate
  rcases le_total φ (1 / 2) with h2 | h2
  · have hv : 0 ≤ 1 - 2 * φ := by linarith only [h2]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (4835928626697 * (1 - 2 * φ) ^ 14 + 148930613655516 * φ * (1 - 2 * φ) ^ 13 +
          1982352047191453 * φ ^ 2 * (1 - 2 * φ) ^ 12 +
          15785692590715544 * φ ^ 3 * (1 - 2 * φ) ^ 11 +
          84425355511835807 * φ ^ 4 * (1 - 2 * φ) ^ 10 +
          319506480467867308 * φ ^ 5 * (1 - 2 * φ) ^ 9 +
          873224718391137349 * φ ^ 6 * (1 - 2 * φ) ^ 8 +
          1719370762179888592 * φ ^ 7 * (1 - 2 * φ) ^ 7 +
          2387426454949111366 * φ ^ 8 * (1 - 2 * φ) ^ 6 +
          2247759375876514248 * φ ^ 9 * (1 - 2 * φ) ^ 5 +
          1358406137953636128 * φ ^ 10 * (1 - 2 * φ) ^ 4 +
          515910774562918784 * φ ^ 11 * (1 - 2 * φ) ^ 3 +
          172059001316995072 * φ ^ 12 * (1 - 2 * φ) ^ 2 +
          82940040072134656 * φ ^ 13 * (1 - 2 * φ) + 23895791434989568 * φ ^ 14)
          / 10017875000000000 by positivity) ?_
    ring
  rcases le_total φ 1 with h3 | h3
  · have hu : 0 ≤ 2 * φ - 1 := by linarith only [h2]
    have hv : 0 ≤ 1 - φ := by linarith only [h3]
    refine le_of_le_of_eq (show (0 : ℝ) ≤
        (23895791434989568 * (1 - φ) ^ 14 + 251601040017719296 * (2 * φ - 1) * (1 - φ) ^ 13 +
          1268355500963295232 * (2 * φ - 1) ^ 2 * (1 - φ) ^ 12 +
          3777542197950721664 * (2 * φ - 1) ^ 3 * (1 - φ) ^ 11 +
          7238117470477250208 * (2 * φ - 1) ^ 4 * (1 - φ) ^ 10 +
          9351435493711065848 * (2 * φ - 1) ^ 5 * (1 - φ) ^ 9 +
          8345026235441440606 * (2 * φ - 1) ^ 6 * (1 - φ) ^ 8 +
          5174860778692850752 * (2 * φ - 1) ^ 7 * (1 - φ) ^ 7 +
          2204763802668996829 * (2 * φ - 1) ^ 8 * (1 - φ) ^ 6 +
          625096780130473538 * (2 * φ - 1) ^ 9 * (1 - φ) ^ 5 +
          110955130001686482 * (2 * φ - 1) ^ 10 * (1 - φ) ^ 4 +
          11118182826983504 * (2 * φ - 1) ^ 11 * (1 - φ) ^ 3 +
          572168609706618 * (2 * φ - 1) ^ 12 * (1 - φ) ^ 2 +
          29381508753036 * (2 * φ - 1) ^ 13 * (1 - φ) + 2591169828792 * (2 * φ - 1) ^ 14)
          / 10017875000000000 by positivity) ?_
    ring
  have hu : 0 ≤ φ - 1 := by linarith only [h3]
  have hv : 0 ≤ 7 - 4 * φ := by linarith only [h1]
  refine le_of_le_of_eq (show (0 : ℝ) ≤
      (863723276264 * (7 - 4 * φ) ^ 14 + 91539749923924 * (φ - 1) * (7 - 4 * φ) ^ 13 +
        5756791505227574 * (φ - 1) ^ 2 * (7 - 4 * φ) ^ 12 +
        191136558337946144 * (φ - 1) ^ 3 * (7 - 4 * φ) ^ 11 +
        3560484475557246454 * (φ - 1) ^ 4 * (7 - 4 * φ) ^ 10 +
        39066856608514976822 * (φ - 1) ^ 5 * (7 - 4 * φ) ^ 9 +
        258413550280154360427 * (φ - 1) ^ 6 * (7 - 4 * φ) ^ 8 +
        1266080461689400156752 * (φ - 1) ^ 7 * (7 - 4 * φ) ^ 7 +
        10596473571066848830362 * (φ - 1) ^ 8 * (7 - 4 * φ) ^ 6 +
        123499902587193078605792 * (φ - 1) ^ 9 * (7 - 4 * φ) ^ 5 +
        981251208879072405210664 * (φ - 1) ^ 10 * (7 - 4 * φ) ^ 4 +
        4786453678613921326337024 * (φ - 1) ^ 11 * (7 - 4 * φ) ^ 3 +
        14112907779429933170995424 * (φ - 1) ^ 12 * (7 - 4 * φ) ^ 2 +
        23309686953353294624671744 * (φ - 1) ^ 13 * (7 - 4 * φ) +
        16653408677042147287781504 * (φ - 1) ^ 14)
        / 15971728523625000000000 by positivity) ?_
  ring

/-- Nonnegativity of the variance certificate for `r = 1` and `0 ≤ d ≤ 0.40`. -/
private theorem self_variance_cert_centered {d φ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 0.40)
    (h0 : 0 ≤ φ) (h1 : φ ≤ 7 / 4) :
    0 ≤ lengthCertificate 1 (-1 + 0.04 * d) 0.07 0.0072
      (0.0088 * d) (603 / 57245 + (-0.0054) * d)
      (0 + (-0.017) * d) (-0.015) 0.058 d φ :=
  lengthCertificate_nonneg_of_endpoints (d0 := 0) (d1 := 0.40) (by norm_num) (by norm_num)
    (by norm_num) hd0 hd1 (variance_centered_left h0 h1)
    (variance_centered_right h0 h1)

/-- The radius-one entry for spread at most `0.40` in III.1.6. -/
theorem self_lengthVariance_one_le_small {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hd : spread x ≤ 0.40) :
    lengthVariance x 1 ≤ 0.0126 * spread x := by
  have hdnn := spread_nonneg x
  have hp1 : ∀ i, -1 ≤ x i - 1 := fun i => by linarith only [hx i]
  have hb : ∀ i, x i - 1 ≤ 1.6 := fun i => by
    nlinarith only [sq_sub_one_le_spread hsum i, hd, sq_nonneg (x i - 1 - 1.6)]
  obtain ⟨hA3l, hA3u, hA4u⟩ := power_sums_bounds hp1 hb
  have hsp : ∑ i, (x i - 1) ^ 2 = 7 * spread x := by unfold spread; field_simp
  have hxa : ∀ i, x i ≤ (7 / 4) ^ 2 := fun i => by linarith only [hb i]
  rw [hsp] at hA3l hA3u hA4u
  have h2 := mul_nonneg hdnn (sub_nonneg.mpr hd)
  have hV := lengthVariance_le_interpolate x (r := 1) (θ := 1) (r0 := 1) (r1 := 1)
    (c0 := 0) (c1 := -1 + 0.04 * spread x) (by norm_num) (by norm_num) (by ring)
  rw [sub_self, zero_mul, zero_add, one_mul] at hV
  refine hV.trans ((integral_sq_le_of_lengthCertificate hx hsum (a := 7 / 4) (by norm_num) hxa
    (ε := 0.07) (lam := 0.0072) (by norm_num) (by norm_num)
    (fun φ hφ0 hφa => self_variance_cert_centered hdnn hd hφ0 hφa)).trans ?_)
  rw [hsp]
  ring_nf at hA3l hA3u hA4u h2 ⊢
  linarith only [hA3l, hA3u, hA4u, hdnn, h2]

variable {k : ℕ} {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

private theorem even_mean_le_of_variance (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.51)
    {b : ℝ} (hv : 21 * lengthVariance x 1 ≤ b * spread x) :
    14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + b * spread x * (sixHarmonics u x).U := by
  obtain ⟨-, -, -, -, h⟩ := angular_inverse_estimates_wide hu hharm hF hs ht hd
  have hq : ∀ j, 0 ≤ (sixHarmonics u x).q j := by
    intro j
    change 0 ≤ if j = 1 then 0 else degreeMass u j / (linkEnergy u - 6)
    split
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun α _ => harmonicComponentSq_nonneg 6 _ _)
        (sub_nonneg.mpr ht.le)
  have hU : 0 ≤ (sixHarmonics u x).U := tsum_nonneg fun i => hq (2 * i + 4)
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hv hU) _)

/-- The centered even mean estimate (EM2) used in III.1.8. -/
theorem self_even_mean_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hX : x 0 ≤ 2.963) (hd : spread x ≤ 1.51) :
    14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 0.40 * spread x * (sixHarmonics u x).U := by
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs
  have hV := (self_lengthVariance_le hx hsum
    (fun i => (hF.antitone (Fin.zero_le i)).trans hX) hd).2.2
  apply even_mean_le_of_variance hu hharm hF hs ht hd
  linarith only [hV, spread_nonneg x]

/-- The sharper centered even mean estimate (EM2) for spread at most `0.40`. -/
theorem self_even_mean_le_small (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.40) :
    14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 0.265 * spread x * (sixHarmonics u x).U := by
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs
  apply even_mean_le_of_variance hu hharm hF hs ht (hd.trans (by norm_num))
  linarith only [self_lengthVariance_one_le_small hx hsum hd, spread_nonneg x]

end HarmonicMap
