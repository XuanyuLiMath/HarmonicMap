module

public import HarmonicMap.SixSphere.SelfMeanBounds
public import HarmonicMap.SixSphere.SelfJLinear
public import HarmonicMap.SixSphere.SelfJExclusion
public import HarmonicMap.SixSphere.SelfJReserve
public import HarmonicMap.SixSphere.SelfJLeading
public import HarmonicMap.SixSphere.SelfJMean
public import HarmonicMap.SixSphere.SelfJHeight
public import HarmonicMap.SixSphere.SelfJBudget
public import HarmonicMap.SixSphere.SelfJEven

/-!
# The two comparisons with the odd wedge gain

III.1.12, `main.tex` lines 7369–7542. Use the estimates of (MA)
in both rows. Each comparison keeps the exact pair average in
the ordered frame until the final exclusion.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem j_odd {H X γ : ℝ} (hH : 0.4072 ≤ H) (hX : X ≤ 2.19)
    (hγ : 0 ≤ γ) :
    0 < H - 0.10 + γ - 13 / 44 * (0.44 + 2 * γ) * (X - 1) := by
  linarith only [hH, hX, hγ, mul_le_mul_of_nonneg_left hX hγ]

private theorem j_collect
    {F A o r m k σ e V q U RC Q G d T N Y R L B p y : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (ho : 0 < o) (hR : R = 1 + 6 * e)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (h8 : 8 * q ≤ R) (hV : V ≤ y * d)
    (hB : 0 ≤ B) (hB' : 6 * (p + B / 8) ≤ 0.50)
    (hl : L ≤ F - A + Y) (hm : 0.50 ≤ m - k - σ)
    (hb : -(B * q) ≤ Q * q + (-G * 0.265 * d * U + T) + N - y * d * (q + U))
    (hp : RC ≤ R * p)
    (hg : F + o * r + ((m - k - σ) * e - V * (q + U) - RC + Q * q
      - G * 0.265 * d * U + T + N) ≤ A - Y) : L ≤ p + B / 8 := by
  have hc : B * q ≤ R * (B / 8) := by
    linarith only [mul_le_mul_of_nonneg_left h8 hB]
  linarith only [hl, hg, hp, hb, hc, mul_le_mul_of_nonneg_right (hB'.trans hm) he,
    mul_nonneg ho.le hr, mul_le_mul_of_nonneg_right hV (add_nonneg hq hU),
    congrArg (· * (p + B / 8)) hR]

/-- (J1) after (MA). -/
theorem self_j_one {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.925 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.56)
    (hd : spread x ≤ 0.335) (hz' : (sixHarmonics u x).z < 0.50)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.080) (hX : x 0 < 2) :
    let z := (sixHarmonics u x).z
    1.38 / (1 - 0.2407 * z) - 1.6844 - 0.00689 * z +
      (0.0986 + 0.308 * spreadGain x + 0.070 * pairRatio x) * spread x / z -
      0.0348 * spread x ≤ 0.0015 := by
  let D := sixHarmonics u x
  let d := spread x
  let β : ℝ := 0.345
  let γ : ℝ := 0
  let a : ℝ := 0.58
  let h₀ := a * (4.5 - 7.1 * a)
  let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
  let G := 0.36 + 3 * γ / 11 + β * T
  let L₀ := β * a ^ 2
  let JStar := 18 * β * h₀
  let Dm := (110 * L₀ + 5 * JStar) / 7
  let W := 52.5 * L₀ + 16 * G + 135 / 11 * (0.44 + 2 * γ)
  obtain ⟨hs0, hz, hzmax, hZ0, he, hR, -, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink (lt_trans (by norm_num) hs) ht
      (hZ.trans (by norm_num))
  have hz0 : 0 < D.z := div_pos (sub_pos.mpr ht) hs0
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs1 : D.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  have hts : D.t = D.s * D.z := (mul_div_cancel₀ D.t hs0.ne').symm
  have hmean : ‖sphereAverage u‖ ^ 2 ≤ 0.010 := by
    have ht0 : 0 < D.t := sub_pos.mpr ht
    have h : D.B = D.t * D.eStar := (mul_div_cancel₀ D.B ht0.ne').symm
    change D.B ≤ 0.010
    rw [h, hts, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hz he) hs1).trans hze.le
  have hzW : 4.8 * a ^ 2 * (D.w + D.z / 18) =
      4.8 * a ^ 2 * D.z * ((1 - D.s) / D.t + 1 / 18) := by
    rw [← hzw]
    ring
  have hh := self_j_one_height hz hz'.le hw hw0.le hd0 hd
  have hm := self_j_one_mean hs.le hs1 hts hz hz'.le he he'.le hw hw' hze.le hd0 hd
  dsimp only at hh hm
  rw [hzt, hzW] at hh
  rw [hzW] at hm
  have ho := j_odd (le_trans (by norm_num) hh.1) (hX.le.trans (by norm_num))
    (by norm_num [γ] : 0 ≤ γ)
  have hθ := ((self_quadratic_concentration hF hs0 ht).2.1 hd).1
  have hpay := self_j_one_budget hd0 hd hh.1 hh.2 (hc.q_nonneg 2) hθ
  have hb := hpay.trans (self_j_one_even hu.toIsSmoothLink hu.harmonic hF hs0 ht hX.le hd hh.1)
  have hl := self_j_one_leading (J := 7 / 11 + 14 / 99 *
    ((∑ i, x i * (x i - 1) ^ 2) / (7 * d))) hz0 hz'.le hd0 hd (self_pair_ratio_nonneg hx)
  obtain ⟨hAf, hDF, hD₀, hRC⟩ := self_j_one_reserve (s := D.s) hZ0 hZ.le hR hc.v_nonneg hc.v_le
  have hx' : ∀ i, x i ≤ 2 := fun i => (hF.antitone (Fin.zero_le i)).trans hX.le
  have hC := self_j_inverse hx hsum hx' hs.le (hd.trans (by norm_num))
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  obtain ⟨hlo, hhi⟩ := (angular_inverse_estimates_wide hu.toIsSmoothLink hu.harmonic hF
    hs0 ht hd').1
  obtain ⟨hr, hr'⟩ := self_j_one_radius hs0 (lengthMean_pos hF hs0) (lengthMean_mem hF hs0).2.2
    (hd.trans (by norm_num)) hlo hhi
  have hv := (self_short_variance hx hsum (fun i => (hx' i).trans (by norm_num))
    (hd.trans (by norm_num))).2.2.1 _ hr.le hr'.le
  have hem := self_even_mean_le_small hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hd.trans (by norm_num))
  have hV : W ^ 2 * (0.0165 * d) / (4 * 4.6) ≤ 0.43 * d := by
    rw [div_le_iff₀ (by norm_num)]
    dsimp only [W, G, L₀, T, h₀, β, γ, a]
    linarith only [hd0]
  have hJJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hG : 0 ≤ G := by norm_num [G, β, γ, T, h₀, a]
  have hW : 0 < W := by norm_num [W, L₀, G, β, γ, T, h₀, a]
  have hD : 0.50 * Dm ≤ Dm := by norm_num [Dm, JStar, h₀, L₀, a, β]
  have hgc := self_scalar_comparison_jw hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 63)
    (self_j_linear hu.toIsSmoothLink hu.harmonic hF hs.le hX.le hmean)
    (by norm_num : 0 < β) (by norm_num [γ] : 0 ≤ γ) hem hd' hC
    (by norm_num : (0 : ℝ) < 6.5) (by norm_num : (0 : ℝ) < 4.6)
    a 1.6 (0.50 * Dm) (0.0165 * d) hG hJJ hD hAf hDF hD₀ hW hv
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  obtain ⟨hU, h8⟩ := self_even_mass_cost hc
  have h8' : 8 * D.q 2 ≤ D.R₀ := by
    linarith only [h8.trans (mul_le_of_le_one_right hR hc.v_le), hU]
  have hb' := le_trans (show -(0 * D.q 2) ≤ 0 by simp) hb
  have h := j_collect he hro ho rfl (hc.q_nonneg 2) hU h8' hV (le_refl 0)
    (by norm_num : 6 * ((0.0015 : ℝ) + 0 / 8) ≤ 0.50) hl
    (le_trans (by norm_num : (0.50 : ℝ) ≤ 0.8) hm) hb' hRC hgc
  rw [zero_div, add_zero] at h
  exact h

/-- (J2) after the first spread improvement. -/
theorem self_j_two {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.925 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.56)
    (hd : spread x ≤ 0.30) (hz' : (sixHarmonics u x).z < 0.50)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.080) (hX : x 0 < 2) :
    let z := (sixHarmonics u x).z
    2.04 / (1 - 0.2407 * z) - 2.1556 - 0.01053 * z +
      (-0.2823 + 0.308 * spreadGain x + 0.0819 * pairRatio x) * spread x / z -
      0.0416 * spread x ≤ 0.0051 + (1.5 / 8) * max (z - 0.44) 0 := by
  let D := sixHarmonics u x
  let d := spread x
  let β : ℝ := 0.51
  let γ : ℝ := 0
  let a : ℝ := 0.59
  let h₀ := a * (4.5 - 7.1 * a)
  let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
  let G := 0.36 + 3 * γ / 11 + β * T
  let L₀ := β * a ^ 2
  let JStar := 18 * β * h₀
  let Dm := (110 * L₀ + 5 * JStar) / 7
  let W := 52.5 * L₀ + 16 * G + 135 / 11 * (0.44 + 2 * γ)
  obtain ⟨hs0, hz, hzmax, hZ0, he, hR, -, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink (lt_trans (by norm_num) hs) ht
      (hZ.trans (by norm_num))
  have hz0 : 0 < D.z := div_pos (sub_pos.mpr ht) hs0
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs1 : D.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  have hts : D.t = D.s * D.z := (mul_div_cancel₀ D.t hs0.ne').symm
  have hmean : ‖sphereAverage u‖ ^ 2 ≤ 0.010 := by
    have ht0 : 0 < D.t := sub_pos.mpr ht
    have h : D.B = D.t * D.eStar := (mul_div_cancel₀ D.B ht0.ne').symm
    change D.B ≤ 0.010
    rw [h, hts, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hz he) hs1).trans hze.le
  have hzW : 4.8 * a ^ 2 * (D.w + D.z / 18) =
      4.8 * a ^ 2 * D.z * ((1 - D.s) / D.t + 1 / 18) := by
    rw [← hzw]
    ring
  have hh := self_j_two_height hz hz'.le hw hw0.le hd0 hd
  have hm := self_j_two_mean hs.le hs1 hts hz hz'.le he hw hw' hze.le hd0 hd
  dsimp only at hh hm
  rw [hzt, hzW] at hh
  rw [hzW] at hm
  have ho := j_odd (le_trans (by norm_num) hh.1) (hX.le.trans (by norm_num))
    (by norm_num [γ] : 0 ≤ γ)
  have hθ := ((self_quadratic_concentration hF hs0 ht).2.2.1 hd).1
  have hpay := self_j_two_budget hz'.le hd0 hd hh.1 hh.2 (hc.q_nonneg 2) hθ
  have hb := hpay.trans (self_j_two_even hu.toIsSmoothLink hu.harmonic hF hs0 ht hX.le hd hh.1)
  have hl := self_j_two_leading (J := 7 / 11 + 14 / 99 *
    ((∑ i, x i * (x i - 1) ^ 2) / (7 * d))) hz0 hz'.le hd0 hd (self_pair_ratio_nonneg hx)
  obtain ⟨hAf, hDF, hD₀, hRC⟩ := self_j_two_reserve (s := D.s) hZ0 hZ.le hR hc.v_nonneg hc.v_le
  have hx' : ∀ i, x i ≤ 2 := fun i => (hF.antitone (Fin.zero_le i)).trans hX.le
  have hC := self_j_inverse hx hsum hx' hs.le (hd.trans (by norm_num))
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  obtain ⟨hlo, hhi⟩ := (angular_inverse_estimates_wide hu.toIsSmoothLink hu.harmonic hF
    hs0 ht hd').1
  obtain ⟨hr, hr'⟩ := self_j_two_radius hs0 (lengthMean_pos hF hs0) (lengthMean_mem hF hs0).2.2
    (hd.trans (by norm_num)) hlo hhi
  have hv := self_seventh_variance hx hsum (fun i => (hx' i).trans (by norm_num))
    (hd.trans (by norm_num)) _ (le_trans (by norm_num) hr.le) hr'.le
  have hem := self_even_mean_le_small hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hd.trans (by norm_num))
  have hV : W ^ 2 * (0.0136 * d) / (4 * 8) ≤ 0.31 * d := by
    rw [div_le_iff₀ (by norm_num)]
    dsimp only [W, G, L₀, T, h₀, β, γ, a]
    linarith only [hd0]
  have hJJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hG : 0 ≤ G := by norm_num [G, β, γ, T, h₀, a]
  have hW : 0 < W := by norm_num [W, L₀, G, β, γ, T, h₀, a]
  have hD : 0.60 * Dm ≤ Dm := by norm_num [Dm, JStar, h₀, L₀, a, β]
  have hgc := self_scalar_comparison_jw hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 63)
    (self_j_linear hu.toIsSmoothLink hu.harmonic hF hs.le hX.le hmean)
    (by norm_num : 0 < β) (by norm_num [γ] : 0 ≤ γ) hem hd' hC
    (by norm_num : (0 : ℝ) < 11.25) (by norm_num : (0 : ℝ) < 8)
    a 1.6 (0.60 * Dm) (0.0136 * d) hG hJJ hD hAf hDF hD₀ hW hv
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  obtain ⟨hU, h8⟩ := self_even_mass_cost hc
  have h8' : 8 * D.q 2 ≤ D.R₀ := by
    linarith only [h8.trans (mul_le_of_le_one_right hR hc.v_le), hU]
  have hB : 0 ≤ 1.5 * max (D.z - 0.44) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
  have hB' : 6 * (0.0051 + 1.5 * max (D.z - 0.44) 0 / 8) ≤ 0.50 := by
    have hm' : max (D.z - 0.44) 0 ≤ 0.06 := max_le (by linarith only [hz']) (by norm_num)
    linarith only [hm']
  have h := j_collect he hro ho rfl (hc.q_nonneg 2) hU h8' hV hB hB' hl
    (le_trans (by norm_num : (0.50 : ℝ) ≤ 1.1) hm) hb hRC hgc
  rw [show 1.5 * max (D.z - 0.44) 0 / 8 = (1.5 / 8) * max (D.z - 0.44) 0 by ring] at h
  exact h

end HarmonicMap
