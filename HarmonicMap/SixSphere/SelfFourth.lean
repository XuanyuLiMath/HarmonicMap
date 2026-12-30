module

public import HarmonicMap.SixSphere.SelfThirdSpread
public import HarmonicMap.SixSphere.SelfFourthBudget
public import HarmonicMap.SixSphere.SelfFourthSlope

/-!
# Row II with the variance term optimized

III.1.9, `main.tex` lines 6644–6682. Use κ = 6.3 and all positive
Young parameters to recover the square-root bound, including zero mean.
-/

open Metric
open scoped Real

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem short_optimum {F L W d q R e : ℝ} (hw : W ≤ 25.74) (hw0 : 0 ≤ W)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hv : 8 * q ≤ R) (he : 0 ≤ e)
    (h : ∀ σ : ℝ, 0 < σ → F ≤ L + σ * e + W ^ 2 * (0.019 * d) / (4 * σ) * q) :
    F ≤ L + 1.26 * √(d * R * e) := by
  have hR : 0 ≤ R := le_trans (by positivity) hv
  refine le_trans (self_mean_optimum (L := L) (d := 19 / 22 * d)
    hw hw0 (by positivity) hq hv he ?_) ?_
  · intro σ hσ
    rw [show 0.022 * (19 / 22 * d) = 0.019 * d by ring]
    exact h σ hσ
  · apply add_le_add_right
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [mul_nonneg (mul_nonneg hd hR) he]

private theorem fourth_collect
    {F A o r m k M e W q U RC Q G d T N R v B L z Z : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (ho : 0 < o)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (h8 : 8 * (q + U) ≤ R * v)
    (hR : 0 ≤ R) (hv : v ≤ 1) (hZ : Z = z * R) (hz : 0 ≤ z)
    (hw : W ≤ 25.74) (hw0 : 0 ≤ W) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (henv : B / 8 ≤ 0.15 * max (z - 0.60) 0)
    (hl : L ≤ F - A) (hm : M ≤ m - k)
    (hb : -(B * q) ≤ Q * q + (-G * 0.40 * d * U + T) + N)
    (hp : RC ≤ R * ((0.087 + 0.132 * Z) * v * (1 - v)))
    (hg : ∀ σ : ℝ, 0 < σ →
      F + o * r + ((m - k - σ) * e - W ^ 2 * (0.019 * d) / (4 * σ) * (q + U)
        - RC + Q * q - G * 0.40 * d * U + T + N) ≤ A) :
    L + M * e ≤ R * ((0.087 + 0.132 * z * R) / 4 + 0.15 * max (z - 0.60) 0)
      + 1.26 * √(d * R * e) := by
  have h8' := h8.trans (mul_le_of_le_one_right hR hv)
  have hbc : B * q ≤ R * (0.15 * max (z - 0.60) 0) := by
    linarith only [mul_le_mul_of_nonneg_left henv hR, mul_nonneg hB hU,
      mul_le_mul_of_nonneg_left h8' hB]
  subst Z
  have hrc : RC ≤ R * ((0.087 + 0.132 * z * R) / 4) := by
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ hR)
    linarith only [mul_nonneg (show 0 ≤ 0.087 + 0.132 * (z * R) by positivity)
      (sq_nonneg (v - 0.5))]
  apply short_optimum hw hw0 hd (add_nonneg hq hU) h8' he
  intro σ hσ
  linarith only [hg σ hσ, hl, hbc, hrc, hb, mul_le_mul_of_nonneg_right hm he,
    mul_nonneg ho.le hr]

/-- **(G3)**, the improved normalized mean estimate when z ≥ .58. -/
theorem self_mean_lt_023 {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.704 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 2.323)
    (h47 : spread x ≤ 0.47) (hz' : (sixHarmonics u x).z < 0.94)
    (he' : (sixHarmonics u x).eStar < 0.065) (hz58 : 0.58 ≤ (sixHarmonics u x).z) :
    (sixHarmonics u x).eStar < 0.023 := by
  by_contra! he23
  have hd : spread x ≤ 0.75 := h47.trans (by norm_num)
  let D := sixHarmonics u x
  let d := spread x
  let β : ℝ := 0.42
  let γ : ℝ := 0.08
  let a : ℝ := 0.56
  let h₀ := a * (4.5 - 7.1 * a)
  let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
  let G := 0.36 + 3 * γ / 11 + β * T
  let L₀ := β * a ^ 2
  let JStar := 18 * β * h₀
  let Dm := (110 * L₀ + 5 * JStar) / 7
  obtain ⟨hs0, hz, hzmax, -, he, hR, hr, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink hs ht hZ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hz0 : 0 < D.z := div_pos ht0 hs0
  have hZr : D.Z₀ = D.z * D.R₀ := by
    change (D.t + 6 * D.B) / D.s = D.t / D.s * (1 + 6 * (D.B / D.t))
    have h : 0 < D.s := hs0
    field_simp
  obtain ⟨hR', hw0, hs', hX, hJ⟩ := self_short_range hu hF hs0 ht hz' he'
  have hX' : x 0 ≤ 2.963 := hX.le.trans (by norm_num)
  have hx := (frame_facts hF hs0).1
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  have hm := self_short_mean_rows β γ hz hz'.le he hw hw' hd0
  rw [hzt] at hm
  have ho := (self_row_odd_coefficient β γ (t := (sixHarmonics u x).t)
    hz hzmax hr hd0 (sub_pos.mpr ht).le ht' hX').2 rfl rfl
  rw [hzw] at ho
  have hM := hm.2.2.1 rfl rfl
  rw [← ho.1] at hM
  have hupp := (self_upper_h β γ hz hzmax.le hw (hw0.le.trans (by norm_num))
    (hzt.trans_lt ht') hd0).2 rfl rfl
  rw [hzt, ← ho.1] at hupp
  obtain ⟨-, -, hG, -, hW, hW', -, -, -, -, -, hAf, hDF, -⟩ :=
    (self_row_constants β γ).2.2 rfl rfl
  have hG0 : 0.71595 < G := hG
  have hH := (le_trans (show 0.53452 ≤ 1.4 * (0.3818 : ℝ) by norm_num)
    (mul_le_mul_of_nonneg_left hm.1 (by norm_num))).trans
      ((le_add_of_nonneg_right (div_nonneg
        (mul_nonneg (show 0 ≤ G from le_trans (by norm_num) hG0.le) hd0)
        (by norm_num))).trans_eq ho.1.symm)
  have henv := self_fourth_budget hz0 hz'.le hd0 h47 hH hupp
  have hb := (self_short_even hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hX.le.trans (by norm_num)) hd β γ _).2.1 rfl rfl hH
  simp only [one_mul, sub_self, mul_zero, add_zero] at hb
  have hl := (self_short_leading β γ hz0 hz'.le hd0 hJ.le).2.1 rfl rfl
  have hp := (self_short_reserve β γ hs'.le hz hZr hR hR'.le hc.v_nonneg hc.v_le).2.1 rfl rfl
  obtain ⟨-, hC, -, -, hv, -⟩ := self_short_inputs hu hF hs0 ht hz' he' hd
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  have hem := self_even_mean_le hu.toIsSmoothLink hu.harmonic hF hs0 ht hX' hd'
  have hJJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  obtain ⟨hU, h8⟩ := self_even_mass_cost hc
  apply (not_le_of_gt (self_fourth_mean hz58 hz'.le hd0 h47 he23 he'.le))
  refine fourth_collect he hro ho.2 (hc.q_nonneg 2) hU h8 hR hc.v_le hZr hz hW'.le
    (le_trans (by norm_num) hW.le) hd0 (le_max_right _ _) henv hl hM hb hp.2 ?_
  intro σ hσ
  have hgc := self_scalar_comparison hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 69.5)
    (isLinearBound_self hu hs ht ht') (by norm_num : 0 < β) (by norm_num : 0 ≤ γ)
    hem hd' (hC h47) (by norm_num : (0 : ℝ) < 6.3) hσ
    a 1.6 Dm (0.019 * d) (le_trans (by norm_num) hG0.le) hJJ le_rfl
    (lt_trans (by norm_num) hAf) hDF hp.1 (lt_trans (by norm_num) hW) hv
  simp only [Dm, JStar, L₀, h₀, sub_self, mul_zero, add_zero] at hgc
  exact hgc

end HarmonicMap
