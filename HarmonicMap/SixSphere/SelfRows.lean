module

public import HarmonicMap.SixSphere.CoupledScalars
public import HarmonicMap.SixSphere.SelfEvenBudget
public import HarmonicMap.SixSphere.SelfEvenMean
public import HarmonicMap.SixSphere.SelfInverseMoments
public import HarmonicMap.SixSphere.SelfMeanRows
public import HarmonicMap.SixSphere.SelfRadius
public import HarmonicMap.SixSphere.SelfScalarComparison
public import HarmonicMap.SixSphere.SelfLinearBound

/-!
# The first two comparisons for a smooth self-link

III.1.8. Apply (MM), (MM2), (22) and (RC) before interpolation.
The full lowering payment is used in both rows.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem self_row_finish
    {F o r m k σ e V q U RC Q G d T A R v B p M rhs : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (ho : 0 < o)
    (hm : M ≤ m - k)
    (hb : -(R * v * B) ≤ Q * q + (-G * 0.40 * d * U + T) + A - V * (q + U))
    (hp : RC ≤ R * p)
    (hg : F + o * r + ((m - k - σ) * e - V * (q + U) - RC + Q * q
      - G * 0.40 * d * U + T + A) ≤ rhs) :
    F + (M - σ) * e ≤ rhs + R * (p + v * B) := by
  linarith only [hg, hp, hb, mul_le_mul_of_nonneg_right hm he, mul_nonneg ho.le hr]

/-- The identity relating the auxiliary mean parameters to the original link. -/
theorem self_row_data {u : 𝔼 → 𝔼} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 6 u) (hs : 0.704 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hZ : (sixHarmonics u x).Z₀ < 2.323) :
    let D := sixHarmonics u x
    let r := (1 - D.s) / D.t
    0 < D.s ∧ 0 ≤ D.z ∧ D.z < 2.323 ∧ 0 ≤ D.Z₀ ∧
    0 ≤ D.eStar ∧ 0 ≤ D.R₀ ∧ 0 ≤ r ∧ 0 ≤ D.w ∧ D.z * r = D.w ∧
    D.z / (1 + D.w) = D.t := by
  intro D r
  have hs0 : 0 < D.s := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hz : 0 ≤ D.z := div_nonneg ht0.le hs0.le
  have hzz : D.z ≤ D.Z₀ := div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))) hs0.le
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hR : 0 ≤ D.R₀ := by change 0 ≤ 1 + 6 * D.eStar; positivity
  obtain ⟨hsum, -, -, h₁, hn⟩ := degreeMass_sums hu
  have h1 : D.s ≤ 1 := h₁.ge.trans (le_hasSum hsum 1 fun j _ => hn j)
  refine ⟨hs0, hz, hzz.trans_lt hZ, hz.trans hzz, he, hR,
    div_nonneg (sub_nonneg.mpr h1) ht0.le, div_nonneg (sub_nonneg.mpr h1) hs0.le, ?_, ?_⟩
  · change D.t / D.s * ((1 - D.s) / D.t) = (1 - D.s) / D.s
    field_simp
  · change D.t / D.s / (1 + (1 - D.s) / D.s) = D.t
    have h : 1 + (1 - D.s) / D.s = 1 / D.s := by field_simp; ring
    rw [h]
    field_simp

/-- Row I after (22) and the projection estimate, before replacing H by (23). -/
theorem self_comparison_one {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.704 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 2.323)
    (hX : x 0 ≤ 2.963) (hd : spread x ≤ 1.51)
    {Y : ℝ} (hY : (spread x ≤ 1.35 ∧ Y = 0.030) ∨ Y = 0.097) :
    let β : ℝ := 0.30
    let γ : ℝ := 0.02
    let a : ℝ := 0.56
    let D := sixHarmonics u x
    let r := (1 - D.s) / D.t
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let g := D.t / (1 - 8 * D.t / 27)
    let F₀ := 4 / (1 - 13 * D.z / 54) - L / 18 - 3.5 * b₂
      - 0.8 * a ^ 2 * (1 + 2 * D.z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + D.z / 18)
    let B := (L + 0.8 * a ^ 2 * D.z + 4.8 * a ^ 2 * D.z * (r + 1 / 18) + T * spread x
      + 4 * g / (1 - 13 * D.z / 54)) / 18
    let Θ := (∑ i, x i * (x i - 1) ^ 2) / (7 * spread x)
    let J := 7 / 11 + 14 / 99 * Θ
    let A₀ := 0.36 + 3 * γ / 11
    let H := β * B + A₀ * spread x / 18
    let d := spread x
    let Bq := (max (10 * H - 5.53 + 101.5 * (0.098 * d + 0.036) /
      (12 * H + 2.04 - 0.242 * d)) 0 + 0.845 * d) / 8
    let proj := Y * (1 - D.vStar) + 0.394 * D.vStar * (1 - D.vStar)
    β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁
      + γ * (23 / 11 - J - D.z / 66)) * D.m
      + ((5.45 - 0.806 * d + 0.74 * D.z + 1.45 * D.z ^ 2) - 3) * D.eStar
      ≤ 0.66 + 14 / 11 * γ + D.R₀ * (proj + D.vStar * Bq) := by
  intro β γ a D r h₀ b₂ T L g F₀ F₁ B Θ J A₀ H d Bq proj
  let G := A₀ + β * T
  let L₀ := β * a ^ 2
  let JStar := 18 * β * h₀
  let Dm := (110 * L₀ + 5 * JStar) / 7
  obtain ⟨hs0, hz, hz', hZ0, he, hR, hr, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink hs ht hZ
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := by
    exact hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  have hm := self_mean_rows β γ hz hz'.le he hw hw' hd0
  rw [hzt] at hm
  have ho := (self_row_odd_coefficient β γ (t := (sixHarmonics u x).t)
    hz hz' hr hd0 (sub_pos.mpr ht).le ht' hX).1 rfl rfl
  rw [hzw] at ho
  have hM := hm.2.1 rfl rfl
  rw [← ho.1] at hM
  have hH : 0.3818 + G * d / 18 ≤ H := by
    apply le_trans _ ho.1.ge
    exact add_le_add_left hm.1 _
  have hd' : spread x ≤ 1.51 := hd
  have hb := (self_even_budget hu.toIsSmoothLink hu.harmonic hF hs0 ht hX hd' β γ H).1
    rfl rfl hH
  have hv := (self_radius_variance hu.toIsSmoothLink hu.harmonic hF hs0 ht hX hd').1.2.2
  have hem := self_even_mean_le hu.toIsSmoothLink hu.harmonic hF hs0 ht hX hd'
  have htab := self_inverse_moment_table hx hsum
    (fun i => (hF.antitone (Fin.zero_le i)).trans hX) hs.le
  obtain ⟨C, hC, hC0, hCY⟩ : ∃ C, IsInverseMomentConstant D.s x C ∧ 0 < C ∧
      ((C ≤ 0.164 ∧ Y = 0.030) ∨ (C ≤ 0.213 ∧ Y = 0.097)) := by
    rcases hY with ⟨hd1, hY⟩ | hY
    · exact ⟨0.164, htab.2.1 hd1, by norm_num, .inl ⟨le_rfl, hY⟩⟩
    · exact ⟨0.213, htab.2.2 hd', by norm_num, .inr ⟨le_rfl, hY⟩⟩
  have hp := (self_row_projection_cost β γ hs hZ0 hZ hR hc.v_nonneg hc.v_le hC0).1 rfl rfl
  obtain ⟨-, -, hG, -, hW, -, -, -, -, -, -, hAf, hDF, -⟩ :=
    (self_row_constants β γ).2.1 rfl rfl
  have hG0 : 0 ≤ G := le_trans (by norm_num) hG.le
  have hJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hgc := self_scalar_comparison hu hF hs0 ht ht' hz' (by norm_num : (0 : ℝ) < 69.5)
    (isLinearBound_self hu hs ht ht') (by norm_num : 0 < β) (by norm_num : 0 ≤ γ)
    hem hd' hC (by norm_num : (0 : ℝ) < 4.5) (by norm_num : (0 : ℝ) < 3)
    a 1.6 Dm (0.024 * d) hG0 hJ le_rfl (lt_trans (by norm_num) hAf) hDF
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  rcases hCY with ⟨hC', hY'⟩ | ⟨hC', hY'⟩
  · have hcost := hp.2.2.1 hC'
    have hg := hgc hcost.1 (lt_trans (by norm_num) hW) hv
    simp only [Dm, JStar, L₀, h₀, sub_self, mul_zero, add_zero] at hg
    unfold proj
    rw [hY']
    exact self_row_finish he hro ho.2 hM hb hcost.2 hg
  · have hcost := hp.2.2.2 hC'
    have hg := hgc hcost.1 (lt_trans (by norm_num) hW) hv
    simp only [Dm, JStar, L₀, h₀, sub_self, mul_zero, add_zero] at hg
    unfold proj
    rw [hY']
    exact self_row_finish he hro ho.2 hM hb hcost.2 hg

private theorem self_extra_mean {m M t R : ℝ} (h : M ≤ m - 6.3 * (t * R)) :
    M - 2.7 * (t * R) ≤ m - 9 * (t * R) := by linarith only [h]

/-- Row II for the first exclusion, with κ = 9 and σ = 3.6. -/
theorem self_comparison_two {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.704 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 2.323)
    (hX : x 0 ≤ 2.963) (hd : spread x ≤ 0.75) :
    let β : ℝ := 0.42
    let γ : ℝ := 0.08
    let a : ℝ := 0.56
    let D := sixHarmonics u x
    let r := (1 - D.s) / D.t
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let g := D.t / (1 - 8 * D.t / 27)
    let F₀ := 4 / (1 - 13 * D.z / 54) - L / 18 - 3.5 * b₂
      - 0.8 * a ^ 2 * (1 + 2 * D.z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + D.z / 18)
    let B := (L + 0.8 * a ^ 2 * D.z + 4.8 * a ^ 2 * D.z * (r + 1 / 18) + T * spread x
      + 4 * g / (1 - 13 * D.z / 54)) / 18
    let Θ := (∑ i, x i * (x i - 1) ^ 2) / (7 * spread x)
    let J := 7 / 11 + 14 / 99 * Θ
    let A₀ := 0.36 + 3 * γ / 11
    let H := β * B + A₀ * spread x / 18
    let d := spread x
    let Bq := (max (10 * H - 7.73 + 166 * (0.098 * d + 0.036) /
      (12 * H + 4.15 - 0.48 * d)) 0 + 1.02 * d) / 8
    let proj := (0.131 + 0.144 * D.Z₀) * D.vStar * (1 - D.vStar)
    β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁
      + γ * (23 / 11 - J - D.z / 66)) * D.m
      + ((8.81 - 1.13 * d + 1.036 * D.z + 2.03 * D.z ^ 2) - 2.7 * (D.t * D.R₀) - 3.6) * D.eStar
      ≤ 0.66 + 14 / 11 * γ + D.R₀ * (proj + D.vStar * Bq) := by
  intro β γ a D r h₀ b₂ T L g F₀ F₁ B Θ J A₀ H d Bq proj
  let G := A₀ + β * T
  let L₀ := β * a ^ 2
  let JStar := 18 * β * h₀
  let Dm := (110 * L₀ + 5 * JStar) / 7
  obtain ⟨hs0, hz, hz', hZ0, he, hR, hr, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink hs ht hZ
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := by
    exact hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  have hm := self_mean_rows β γ hz hz'.le he hw hw' hd0
  rw [hzt] at hm
  have ho := (self_row_odd_coefficient β γ (t := (sixHarmonics u x).t)
    hz hz' hr hd0 (sub_pos.mpr ht).le ht' hX).2 rfl rfl
  rw [hzw] at ho
  have hM := hm.2.2 rfl rfl
  rw [← ho.1] at hM
  have hH : 1.4 * 0.3818 + G * d / 18 ≤ H := by
    apply le_trans _ ho.1.ge
    exact add_le_add_left (mul_le_mul_of_nonneg_left hm.1 (by norm_num)) _
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  have hb := (self_even_budget hu.toIsSmoothLink hu.harmonic hF hs0 ht hX hd' β γ H).2
    rfl rfl hH
  have hv := (self_radius_variance hu.toIsSmoothLink hu.harmonic hF hs0 ht hX hd').2.2.2
  have hem := self_even_mean_le hu.toIsSmoothLink hu.harmonic hF hs0 ht hX hd'
  have htab := self_inverse_moment_table hx hsum
    (fun i => (hF.antitone (Fin.zero_le i)).trans hX) hs.le
  have hC := htab.1 hd
  have hp := ((self_row_projection_cost β γ hs hZ0 hZ hR hc.v_nonneg hc.v_le
    (by norm_num : (0 : ℝ) < 0.120)).2 rfl rfl le_rfl).2.2.1
  obtain ⟨-, -, hG, -, hW, -, -, -, -, -, -, hAf, hDF, -⟩ :=
    (self_row_constants β γ).2.2 rfl rfl
  have hG0 : 0 ≤ G := le_trans (by norm_num) hG.le
  have hJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hgc := self_scalar_comparison hu hF hs0 ht ht' hz' (by norm_num : (0 : ℝ) < 69.5)
    (isLinearBound_self hu hs ht ht') (by norm_num : 0 < β) (by norm_num : 0 ≤ γ)
    hem hd' hC (by norm_num : (0 : ℝ) < 9) (by norm_num : (0 : ℝ) < 3.6)
    a 1.6 Dm (0.022 * d) hG0 hJ le_rfl (lt_trans (by norm_num) hAf) hDF
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  have hg := hgc hp.1 (lt_trans (by norm_num) hW) hv
  simp only [Dm, JStar, L₀, h₀, sub_self, mul_zero, add_zero] at hg
  have hm' := self_extra_mean (t := D.t) (R := D.R₀) hM
  exact self_row_finish he hro ho.2 hm' hb.1 hp.2 hg

end HarmonicMap
