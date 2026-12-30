module

public import HarmonicMap.SixSphere.SelfShortCollect
public import HarmonicMap.SixSphere.SelfThirdEnvelope
public import HarmonicMap.SixSphere.SelfThirdTangents
public import HarmonicMap.SixSphere.SelfShortReserve

/-!
# The second improvement of the spread

III.1.9, `main.tex` lines 6596–6641. Apply row I on the short range
with κ = 5.8, σ = 3.45 and the inverse constant .108.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem change_mean_payment {x M t : ℝ} (h : M ≤ x - 4.5 * t) :
    M - 1.3 * t ≤ x - 5.8 * t := by linarith only [h]

/-- The next spread bound after (G2). -/
theorem self_spread_lt_047 {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.704 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 2.323)
    (hd : spread x ≤ 0.75) (hz' : (sixHarmonics u x).z < 0.94)
    (he' : (sixHarmonics u x).eStar < 0.065) : spread x < 0.47 := by
  by_contra! h47
  let D := sixHarmonics u x
  let d := spread x
  let β : ℝ := 0.30
  let γ : ℝ := 0.02
  let a : ℝ := 0.56
  let h₀ := a * (4.5 - 7.1 * a)
  let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
  let G := 0.36 + 3 * γ / 11 + β * T
  let L₀ := β * a ^ 2
  let JStar := 18 * β * h₀
  let Dm := (110 * L₀ + 5 * JStar) / 7
  let W := 52.5 * L₀ + 16 * G + 135 / 11 * (0.44 + 2 * γ)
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
  have hts : D.t ≤ D.z := hzt.symm.le.trans (div_le_self hz (le_add_of_nonneg_right hw))
  have hm := self_short_mean_rows β γ hz hz'.le he hw hw' hd0
  rw [hzt] at hm
  have ho := (self_row_odd_coefficient β γ (t := (sixHarmonics u x).t)
    hz hzmax hr hd0 (sub_pos.mpr ht).le ht' hX').1 rfl rfl
  rw [hzw] at ho
  have hM := hm.2.1 rfl rfl
  rw [← ho.1] at hM
  have hupp := (self_upper_h β γ hz hzmax.le hw (hw0.le.trans (by norm_num))
    (hzt.trans_lt ht') hd0).1 rfl rfl
  rw [hzt, ← ho.1] at hupp
  obtain ⟨-, -, hG, -, hW, hW', -, -, -, -, -, hAf, hDF, -⟩ :=
    (self_row_constants β γ).2.1 rfl rfl
  have hG0 : 0.60412 < G := hG
  have hH := (add_le_add hm.1
    (show 0.03356 * d ≤ G * d / 18 by
      linarith only [hd0, mul_le_mul_of_nonneg_right hG0.le hd0])).trans_eq ho.1.symm
  have henv := self_third_envelope hz0 hz'.le h47 hd hc.v_nonneg hc.v_le hH hupp
  have hb := (self_short_even hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hX.le.trans (by norm_num)) hd β γ _).1 rfl rfl
    (le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hd0)) hH)
  simp only [one_mul, sub_self, mul_zero, add_zero] at hb
  have hl := (self_short_leading β γ hz0 hz'.le hd0 hJ.le).1 rfl rfl
  have hp := (self_short_reserve β γ hs'.le hz hZr hR hR'.le hc.v_nonneg hc.v_le).1 rfl rfl
  obtain ⟨hC, -, -, hv, -⟩ := self_short_inputs hu hF hs0 ht hz' he' hd
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  have hem := self_even_mean_le hu.toIsSmoothLink hu.harmonic hF hs0 ht hX' hd'
  have hV : W ^ 2 * (0.0207 * d) / (4 * 3.45) ≤ 0.64 * d := by
    rw [div_le_iff₀ (by norm_num)]
    dsimp only [W, G, L₀, T, h₀, β, γ, a]
    linarith only [hd0]
  have hJJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hgc := self_scalar_comparison hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 69.5)
    (isLinearBound_self hu hs ht ht') (by norm_num : 0 < β) (by norm_num : 0 ≤ γ)
    hem hd' hC (by norm_num : (0 : ℝ) < 5.8) (by norm_num : (0 : ℝ) < 3.45)
    a 1.6 Dm (0.0207 * d) (le_trans (by norm_num) hG0.le) hJJ le_rfl
    (lt_trans (by norm_num) hAf) hDF hp.1 (lt_trans (by norm_num) hW) hv
  simp only [Dm, JStar, L₀, h₀, sub_self, mul_zero, add_zero] at hgc
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  obtain ⟨hU, h8⟩ := self_even_mass_cost hc
  have h := self_short_collect he hro ho.2 (hc.q_nonneg 2) hU h8 (le_max_right _ _)
    (by positivity) hV hl (change_mean_payment hM) hb hp.2 hgc
  have hle := self_third_collect hz hts hd he rfl hR'.le henv.1 h
  exact (not_lt_of_ge (hle.trans henv.2)) (self_third_tangents hz0 hz'.le h47 hd)

end HarmonicMap
