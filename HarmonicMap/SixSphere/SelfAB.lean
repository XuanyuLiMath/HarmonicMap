module

public import HarmonicMap.SixSphere.SelfSeventh
public import HarmonicMap.SixSphere.SelfConcentration
public import HarmonicMap.SixSphere.SelfABEven
public import HarmonicMap.SixSphere.SelfABBudget
public import HarmonicMap.SixSphere.SelfABMean
public import HarmonicMap.SixSphere.SelfABTangent
public import HarmonicMap.SixSphere.SelfABReserve
public import HarmonicMap.SixSphere.LengthVariance
public import HarmonicMap.SixSphere.SelfMAMean
public import HarmonicMap.SixSphere.SelfMAEven
public import HarmonicMap.SixSphere.SelfMeanVariance
public import HarmonicMap.SixSphere.SelfMACost

/-!
# The two comparisons following quadratic concentration

III.1.10 and III.1.12, `main.tex` lines 6981–7095 and 7278–7312. The projection and variance
payments use the same normalized axes and matched frame in both rows.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem ab_odd {H X γ : ℝ} (hH : 0.4072 ≤ H) (hX : X ≤ 2.19)
    (hγ : 0 ≤ γ) :
    0 < H - 0.10 + γ - 13 / 44 * (0.44 + 2 * γ) * (X - 1) := by
  linarith only [hH, hX, hγ, mul_le_mul_of_nonneg_left hX hγ]

private theorem ab_collect
    {F A o r m k σ e V q U RC Q G d T N R L B p y : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (ho : 0 < o) (hR : R = 1 + 6 * e)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (h8 : 8 * q ≤ R) (hV : V ≤ y * d)
    (hB : 0 ≤ B) (hB' : 6 * (p + B / 8) ≤ 0.50)
    (hl : L ≤ F - A) (hm : 0.50 ≤ m - k - σ)
    (hb : -(B * q) ≤ Q * q + (-G * 0.265 * d * U + T) + N - y * d * (q + U))
    (hp : RC ≤ R * p)
    (hg : F + o * r + ((m - k - σ) * e - V * (q + U) - RC + Q * q
      - G * 0.265 * d * U + T + N) ≤ A) : L ≤ p + B / 8 := by
  have hc : B * q ≤ R * (B / 8) := by
    linarith only [mul_le_mul_of_nonneg_left h8 hB]
  linarith only [hl, hg, hp, hb, hc, mul_le_mul_of_nonneg_right (hB'.trans hm) he,
    mul_nonneg ho.le hr, mul_le_mul_of_nonneg_right hV (add_nonneg hq hU),
    congrArg (· * (p + B / 8)) hR]

private theorem a_radius {s μ d aStar : ℝ} (hs : 0 < s) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hd : d ≤ 0.36) (hlo : √s / μ ≤ aStar) (hhi : aStar ≤ √(s * (1 + 2 * d / 9))) :
    let a : ℝ := 0.56
    let c : ℝ := 1.6
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a)
    let G := fun β γ : ℝ => (0.36 + 3 * γ / 11) + β * T₀
    let W := fun β γ : ℝ =>
      52.5 * (β * a ^ 2) + 16 * G β γ + 135 / 11 * (0.44 + 2 * γ)
    let Lc := fun β : ℝ => 62.5 * β * a * c
    let r := fun β γ : ℝ => (28 * G β γ * μ + Lc β * aStar / √s) / (2 * W β γ)
    0.85 < r 0.32 0 ∧ r 0.32 0 < 1 := by
  have hs' := Real.sqrt_pos.mpr hs
  have hα0 : 1 / μ ≤ aStar / √s := by
    rw [le_div_iff₀ hs']
    exact (le_of_eq (by ring)).trans hlo
  have hα1 : aStar / √s ≤ 1.04 := by
    rw [div_le_iff₀ hs']
    refine hhi.trans ?_
    rw [Real.sqrt_mul hs.le, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hs'.le
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [hd]
  have hα : 2 - μ ≤ aStar / √s := by
    refine le_trans ?_ hα0
    rw [le_div_iff₀ hμ0]
    linarith only [sq_nonneg (μ - 1)]
  dsimp only
  simp only [mul_div_assoc _ aStar]
  rw [lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  constructor <;> linarith only [hμ1, hα, hα1]

private theorem a_leading {z d J : ℝ} (hz : 0 < z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) :
    let β : ℝ := 0.32
    let γ : ℝ := 0
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let F₀ := 4 / (1 - 13 * z / 54) - L / 18 - 3.5 * b₂ - 0.8 * a ^ 2 * (1 + 2 * z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
    let A := 21 * d / (9 + 23 * d)
    let F := β * F₀ + (0.852 + 0.308 * A - 0.02 * z - β * F₁
        + γ * (23 / 11 - J - z / 66)) * (d / z) - (0.66 + 14 / 11 * γ)
    1.28 / (1 - 0.2407 * z) - 1.6355 - 0.00596 * z +
      ((0.1759 + 0.308 * A) / z - 0.03415) * d ≤ F := by
  intro β γ a h₀ b₂ T L F₀ F₁ A F
  have hc : 4 / (1 - 0.2407 * z) ≤ 4 / (1 - 13 * z / 54) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz']) (by linarith only [hz])
  have hβ : 1.28 / (1 - 0.2407 * z) ≤ 0.32 * (4 / (1 - 13 * z / 54)) := by
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hm := div_nonneg hd hz.le
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  have hx (v c : ℝ) : (v / z - c) * d = v * (d / z) - c * d := by ring
  dsimp only [F, F₀, F₁, L, T, h₀, b₂, a, β, γ]
  rw [hx]
  linarith only [hβ, hz, hd, hm, he]

/-- The spread improvement in row A of (G5). -/
theorem self_spread_lt_0335 {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.877 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.807)
    (hd : spread x ≤ 0.36) (hz' : (sixHarmonics u x).z < 0.56)
    (he' : (sixHarmonics u x).eStar < 0.065) :
    spread x < 0.335 := by
  by_contra! hbad
  let D := sixHarmonics u x
  let d := spread x
  let β : ℝ := 0.32
  let γ : ℝ := 0
  let a : ℝ := 0.56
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
  obtain ⟨hw0, -, hX, -, hE⟩ := self_sixth_range hu hF hs0 ht
    (hz'.trans (by norm_num)) he' fun h => False.elim ((not_lt_of_ge h) (hz'.trans (by norm_num)))
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  have hZ' : D.Z₀ ≤ 0.779 := by
    have hid : D.Z₀ = D.z * (1 + 6 * D.eStar) := by
      change (D.t + 6 * D.B) / D.s = D.t / D.s * (1 + 6 * (D.B / D.t))
      have h : 0 < D.s := hs0
      have ht0 : 0 < D.t := sub_pos.mpr ht
      field_simp
    linarith only [hid, hz', mul_le_mul_of_nonneg_left he'.le hz]
  have hzW : 4.8 * a ^ 2 * (D.w + D.z / 18) =
      4.8 * a ^ 2 * D.z * ((1 - D.s) / D.t + 1 / 18) := by
    rw [← hzw]
    ring
  have hh := self_a_height hz hz'.le hw hw0.le hd0 hd
  have hm := self_a_mean hz hz'.le he hw hw' hd0 hd
  dsimp only at hh hm
  rw [hzt, hzW] at hh hm
  have ho := ab_odd (le_trans (by norm_num) hh.1) hX.le
    (by norm_num [γ] : 0 ≤ γ)
  have hθ := ((self_quadratic_concentration hF hs0 ht).1 hd).1
  have hpay := self_a_budget hd0 hd hh.1 hh.2 (hc.q_nonneg 2) hθ
  have hb := hpay.trans (self_a_even hu.toIsSmoothLink hu.harmonic hF hs0 ht hX.le hd hh.1)
  have hl := a_leading (J := 7 / 11 + 14 / 99 *
    ((∑ i, x i * (x i - 1) ^ 2) / (7 * d))) hz0 (hz'.le.trans (by norm_num)) hd0
  obtain ⟨hAf, hDF, hD₀, hRC⟩ := self_a_reserve (s := D.s) hZ0 hZ' hR hc.v_nonneg hc.v_le
  have hx' : ∀ i, x i ≤ 2.19 := fun i => (hF.antitone (Fin.zero_le i)).trans hX.le
  have hC := (self_sixth_inverse hx hsum hx' hs.le (hd.trans (by norm_num))).2
    (hd.trans (by norm_num))
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  obtain ⟨hlo, hhi⟩ := (angular_inverse_estimates_wide hu.toIsSmoothLink hu.harmonic hF
    hs0 ht hd').1
  obtain ⟨hr, hr'⟩ := a_radius hs0 (lengthMean_pos hF hs0) (lengthMean_mem hF hs0).2.2
    (hd.trans (by norm_num)) hlo hhi
  have hv := (lengthVariance_le hx hsum (fun i => (hx' i).trans (by norm_num))
    (hd.trans (by norm_num))).1 _ hr.le hr'.le
  have hem := self_even_mean_le_small hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hd.trans (by norm_num))
  have hV : W ^ 2 * (0.018 * d) / (4 * 4.9) ≤ 0.40 * d := by
    rw [div_le_iff₀ (by norm_num)]
    dsimp only [W, G, L₀, T, h₀, β, γ, a]
    linarith only [hd0]
  have hJJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hG : 0 ≤ G := by norm_num [G, β, γ, T, h₀, a]
  have hW : 0 < W := by norm_num [W, L₀, G, β, γ, T, h₀, a]
  have hD : 0.50 * Dm ≤ Dm := by norm_num [Dm, JStar, h₀, L₀, a, β]
  have hgc := self_scalar_comparison hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 68)
    (isLinearBound_self_68 hu (lt_trans (by norm_num) hs) ht hE)
    (by norm_num : 0 < β) (by norm_num [γ] : 0 ≤ γ) hem hd' hC
    (by norm_num : (0 : ℝ) < 4.8) (by norm_num : (0 : ℝ) < 4.9)
    a 1.6 (0.50 * Dm) (0.018 * d) hG hJJ hD hAf hDF hD₀ hW hv
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  obtain ⟨hU, h8⟩ := self_even_mass_cost hc
  have h8' : 8 * D.q 2 ≤ D.R₀ := by
    linarith only [h8.trans (mul_le_of_le_one_right hR hc.v_le), hU]
  have hb' := le_trans (show -(0 * D.q 2) ≤ 0 by simp) hb
  have h := ab_collect he hro ho rfl (hc.q_nonneg 2) hU h8' hV (le_refl 0)
    (by norm_num : 6 * ((0.0067 : ℝ) + 0 / 8) ≤ 0.50) hl hm hb' hRC hgc
  rw [zero_div, add_zero] at h
  exact (not_lt_of_ge h) (self_a_tangent hz0 hz'.le hbad hd)

private theorem b_radius {s μ d aStar : ℝ} (hs : 0 < s) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hd : d ≤ 0.36) (hlo : √s / μ ≤ aStar) (hhi : aStar ≤ √(s * (1 + 2 * d / 9))) :
    let a : ℝ := 0.58
    let c : ℝ := 1.6
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a)
    let G := fun β γ : ℝ => (0.36 + 3 * γ / 11) + β * T₀
    let W := fun β γ : ℝ =>
      52.5 * (β * a ^ 2) + 16 * G β γ + 135 / 11 * (0.44 + 2 * γ)
    let Lc := fun β : ℝ => 62.5 * β * a * c
    let r := fun β γ : ℝ => (28 * G β γ * μ + Lc β * aStar / √s) / (2 * W β γ)
    0.92 < r 0.465 0.015 ∧ r 0.465 0.015 < 1 := by
  have hs' := Real.sqrt_pos.mpr hs
  have hα0 : 1 / μ ≤ aStar / √s := by
    rw [le_div_iff₀ hs']
    exact (le_of_eq (by ring)).trans hlo
  have hα1 : aStar / √s ≤ 1.04 := by
    rw [div_le_iff₀ hs']
    refine hhi.trans ?_
    rw [Real.sqrt_mul hs.le, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hs'.le
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [hd]
  have hα : 2 - μ ≤ aStar / √s := by
    refine le_trans ?_ hα0
    rw [le_div_iff₀ hμ0]
    linarith only [sq_nonneg (μ - 1)]
  dsimp only
  simp only [mul_div_assoc _ aStar]
  rw [lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  constructor <;> linarith only [hμ1, hα, hα1]

private theorem b_leading {z d J : ℝ} (hz : 0 < z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) (hJ : J ≤ 1.005) :
    let β : ℝ := 0.465
    let γ : ℝ := 0.015
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let F₀ := 4 / (1 - 13 * z / 54) - L / 18 - 3.5 * b₂ - 0.8 * a ^ 2 * (1 + 2 * z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
    let A := 21 * d / (9 + 23 * d)
    let F := β * F₀ + (0.852 + 0.308 * A - 0.02 * z - β * F₁
        + γ * (23 / 11 - J - z / 66)) * (d / z) - (0.66 + 14 / 11 * γ)
    1.86 / (1 - 0.2407 * z) - 2.0599 - 0.0093 * z +
      ((-0.1474 + 0.308 * A) / z - 0.04014) * d ≤ F := by
  intro β γ a h₀ b₂ T L F₀ F₁ A F
  have hc : 4 / (1 - 0.2407 * z) ≤ 4 / (1 - 13 * z / 54) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz']) (by linarith only [hz])
  have hβ : 1.86 / (1 - 0.2407 * z) ≤ 0.465 * (4 / (1 - 13 * z / 54)) := by
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hm := div_nonneg hd hz.le
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  have hx (v c : ℝ) : (v / z - c) * d = v * (d / z) - c * d := by ring
  dsimp only [F, F₀, F₁, L, T, h₀, b₂, a, β, γ]
  rw [hx]
  linarith only [hβ, hz, hd, hm, he, mul_le_mul_of_nonneg_right hJ hm]

/-- Use row B twice, first for (G5) and then with the smaller variance parameter for (MA). -/
theorem self_b_estimates {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.877 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.807)
    (hd : spread x ≤ 0.335) (hz' : (sixHarmonics u x).z < 0.56)
    (he' : (sixHarmonics u x).eStar < 0.065) :
    let D := sixHarmonics u x
    D.z < 0.50 ∧ D.z * D.eStar < 0.010 := by
  intro D
  let d := spread x
  let β : ℝ := 0.465
  let γ : ℝ := 0.015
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
  obtain ⟨hw0, -, hX, -, hE⟩ := self_sixth_range hu hF hs0 ht
    (hz'.trans (by norm_num)) he' fun h => False.elim ((not_lt_of_ge h) (hz'.trans (by norm_num)))
  have hJ := (self_short_range hu hF hs0 ht (hz'.trans (by norm_num)) he').2.2.2.2
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  have hZ' : D.Z₀ ≤ 0.779 := by
    have hid : D.Z₀ = D.z * (1 + 6 * D.eStar) := by
      change (D.t + 6 * D.B) / D.s = D.t / D.s * (1 + 6 * (D.B / D.t))
      have h : 0 < D.s := hs0
      have ht0 : 0 < D.t := sub_pos.mpr ht
      field_simp
    linarith only [hid, hz', mul_le_mul_of_nonneg_left he'.le hz]
  have hzW : 4.8 * a ^ 2 * (D.w + D.z / 18) =
      4.8 * a ^ 2 * D.z * ((1 - D.s) / D.t + 1 / 18) := by
    rw [← hzw]
    ring
  have hθ := ((self_quadratic_concentration hF hs0 ht).2.1 hd).1
  have hl := b_leading hz0 (hz'.le.trans (by norm_num)) hd0 hJ.le
  obtain ⟨hAf, hDF, hD₀, hRC⟩ := self_b_reserve (s := D.s) hZ0 hZ' hR hc.v_nonneg hc.v_le
  have hx' : ∀ i, x i ≤ 2.19 := fun i => (hF.antitone (Fin.zero_le i)).trans hX.le
  have hC := (self_sixth_inverse hx hsum hx' hs.le (hd.trans (by norm_num))).2
    (hd.trans (by norm_num))
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  obtain ⟨hlo, hhi⟩ := (angular_inverse_estimates_wide hu.toIsSmoothLink hu.harmonic hF
    hs0 ht hd').1
  obtain ⟨hr, hr'⟩ := b_radius hs0 (lengthMean_pos hF hs0) (lengthMean_mem hF hs0).2.2
    (hd.trans (by norm_num)) hlo hhi
  have hem := self_even_mean_le_small hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hd.trans (by norm_num))
  have hJJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hG : 0 ≤ G := by norm_num [G, β, γ, T, h₀, a]
  have hW : 0 < W := by norm_num [W, L₀, G, β, γ, T, h₀, a]
  have hD : 0.56 * Dm ≤ Dm := by norm_num [Dm, JStar, h₀, L₀, a, β]
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  obtain ⟨hU, h8⟩ := self_even_mass_cost hc
  have h8' : 8 * D.q 2 ≤ D.R₀ := by
    linarith only [h8.trans (mul_le_of_le_one_right hR hc.v_le), hU]
  have hz50 : D.z < 0.50 := by
    by_contra! hbad
    have hh := self_b_height hz hz'.le hw hw0.le hd0 hd hbad
    have hm := self_b_mean hz hz'.le he he'.le hw hw0.le hw' hd0 hd hbad
    dsimp only at hh hm
    rw [hzt, hzW] at hh hm
    have ho := ab_odd (le_trans (by norm_num) hh.1) hX.le
      (by norm_num [γ] : 0 ≤ γ)
    have hpay := self_b_budget hbad hz'.le hd0 hd hh.1 hh.2 (hc.q_nonneg 2) hθ
    have hb := hpay.trans (self_b_even hu.toIsSmoothLink hu.harmonic hF hs0 ht hX.le hd hh.1)
    have hv := self_seventh_variance hx hsum hx' (hd.trans (by norm_num)) _
      (le_trans (by norm_num) hr.le) hr'.le
    have hV : W ^ 2 * (0.0136 * d) / (4 * 6.5) ≤ 0.345 * d := by
      rw [div_le_iff₀ (by norm_num)]
      dsimp only [W, G, L₀, T, h₀, β, γ, a]
      linarith only [hd0]
    have hgc := self_scalar_comparison hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 68)
      (isLinearBound_self_68 hu (lt_trans (by norm_num) hs) ht hE)
      (by norm_num : 0 < β) (by norm_num [γ] : 0 ≤ γ) hem hd' hC
      (by norm_num : (0 : ℝ) < 9.5) (by norm_num : (0 : ℝ) < 6.5)
      a 1.6 (0.56 * Dm) (0.0136 * d) hG hJJ hD hAf hDF hD₀ hW hv
    have hB : 0 ≤ 0.03 + 2 * (D.z - 0.50) := by linarith only [hbad]
    have hB' : 6 * (0.0106 + (0.03 + 2 * (D.z - 0.50)) / 8) ≤ 0.50 := by
      linarith only [hz']
    have h := ab_collect he hro ho rfl (hc.q_nonneg 2) hU h8' hV hB hB' hl hm hb hRC hgc
    exact (not_lt_of_ge h) (self_b_tangent hbad hz'.le hd0 hd)
  have hh := self_ma_height hz hz50.le hw hw0.le hd0 hd
  have hm := self_ma_mean hz hz50.le he he'.le hw hw0.le hw' hd0 hd
  dsimp only at hh hm
  rw [hzt, hzW] at hh hm
  have ho := ab_odd (le_trans (by norm_num) hh.1) hX.le
    (by norm_num [γ] : 0 ≤ γ)
  have hpay := self_ma_budget hd0 hd hh.1 hh.2 (hc.q_nonneg 2) hθ
  have hb := hpay.trans (self_ma_even hu.toIsSmoothLink hu.harmonic hF hs0 ht hX.le hd hh.1)
  have hv := self_mean_variance hx hsum hx' hd _ hr.le hr'.le
  have hV : W ^ 2 * (0.0134 * d) / (4 * 3.5) ≤ 0.63 * d := by
    rw [div_le_iff₀ (by norm_num)]
    dsimp only [W, G, L₀, T, h₀, β, γ, a]
    linarith only [hd0]
  have hgc := self_scalar_comparison hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 68)
    (isLinearBound_self_68 hu (lt_trans (by norm_num) hs) ht hE)
    (by norm_num : 0 < β) (by norm_num [γ] : 0 ≤ γ) hem hd' hC
    (by norm_num : (0 : ℝ) < 9.5) (by norm_num : (0 : ℝ) < 3.5)
    a 1.6 (0.56 * Dm) (0.0134 * d) hG hJJ hD hAf hDF hD₀ hW hv
  have h := self_ma_collect he hro ho rfl (hc.q_nonneg 2) hU h8' hV hl hm hb hRC hgc
  exact ⟨hz50, self_ma_cost hz0 hz50.le hd0 h⟩

/-- The energy improvement in row B of (G5). -/
theorem self_energy_lt_050 {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.877 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.807)
    (hd : spread x ≤ 0.335) (hz' : (sixHarmonics u x).z < 0.56)
    (he' : (sixHarmonics u x).eStar < 0.065) :
    (sixHarmonics u x).z < 0.50 := by
  exact (self_b_estimates hu hF hs ht ht' hZ hd hz' he').1

/-- The matched-frame alternative through (G5). -/
theorem isometry_or_fifth_bounds_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    ∃ (e f : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
      (α x : Fin 7 → ℝ), IsSingularFrame u e x ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, firstHarmonic u (e i) = α i • f i) ∧
      (∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) ∧
      let D := sixScalars u x
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧
      linkEnergy u / (1 - D.B) - 6 < 1.8 ∧
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.065 ∧ D.z < 0.50 ∧
      D.Z₀ < 0.779 ∧ 0.877 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 2.19 ∧ spread x < 0.335 := by
  rcases isometry_or_fourth_bounds_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hZ, hs,
      hw, hX, hd⟩
  · exact Or.inl h
  have hd' := self_spread_lt_0335 hu hF hs (sub_pos.mp ht) ht' hZ hd.le hz hb
  have hz' := self_energy_lt_050 hu hF hs (sub_pos.mp ht) ht' hZ hd'.le hz hb
  let D := sixScalars u x
  have hZ' : D.Z₀ < 0.779 := by
    have ht0 : 0 < D.t := ht
    have hs0 : 0 < D.s := lt_trans (by norm_num) hs
    have hz0 : 0 < D.z := div_pos ht0 hs0
    have hid : D.Z₀ = D.z * (1 + 6 * D.eStar) := by
      change (D.t + 6 * D.B) / D.s = D.t / D.s * (1 + 6 * (D.B / D.t))
      field_simp
    linarith only [hid, hz, mul_lt_mul_of_pos_left hb hz0]
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz',
    hZ', hs, hw, hX, hd'⟩

end HarmonicMap
