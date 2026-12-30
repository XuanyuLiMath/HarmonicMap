module

public import HarmonicMap.SixSphere.SelfRows
public import HarmonicMap.SixSphere.SelfMeanOptimum

/-!
# Row II with the variance term optimized

III.1.8, `main.tex` lines 6498–6507. Use κ = 6.3 and all positive
Young parameters to recover the square-root bound, including zero mean.
-/

open Metric
open scoped Real

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem self_low_finish
    {F o r m k σ e W d q U RC Q G T A R v B p M rhs : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (ho : 0 < o)
    (hm : M ≤ m - k)
    (hb : -(R * v * B) ≤ Q * q + (-G * 0.40 * d * U + T) + A)
    (hp : RC ≤ R * p)
    (hg : F + o * r + ((m - k - σ) * e - W ^ 2 * (0.022 * d) / (4 * σ) * (q + U)
      - RC + Q * q - G * 0.40 * d * U + T + A) ≤ rhs) :
    F + M * e ≤ rhs + R * (p + v * B) + σ * e + W ^ 2 * (0.022 * d) / (4 * σ) * (q + U) := by
  linarith only [hg, hp, hb, mul_le_mul_of_nonneg_right hm he, mul_nonneg ho.le hr]

/-- Row II before the low-z exclusion, with no variance surcharge in Bq. -/
theorem self_comparison_two_low {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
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
      (12 * H + 4.15 - 0.48 * d)) 0) / 8
    let proj := (0.194 + 0.144 * D.Z₀) * D.vStar * (1 - D.vStar)
    β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁
      + γ * (23 / 11 - J - D.z / 66)) * D.m
      + (8.81 - 1.13 * d + 1.036 * D.z + 2.03 * D.z ^ 2) * D.eStar
      ≤ 0.66 + 14 / 11 * γ + D.R₀ * (proj + D.vStar * Bq) + 1.35 * √(d * D.R₀ * D.eStar) := by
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
    (by norm_num : (0 : ℝ) < 0.120)).2 rfl rfl le_rfl).2.2.2
  obtain ⟨-, -, hG, -, hW, hW', -, -, -, -, -, hAf, hDF, -⟩ :=
    (self_row_constants β γ).2.2 rfl rfl
  have hG0 : 0 ≤ G := le_trans (by norm_num) hG.le
  have hJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hc.q_nonneg (2 * i + 4)
  have h8 : 8 * (D.q 2 + D.U) ≤ D.R₀ := by
    have hR' : 0 < D.R₀ := by change 0 < 1 + 6 * D.eStar; positivity
    have hr : D.R₀ * D.vStar = 8 * D.q 2 + 30 * D.U := mul_div_cancel₀ _ hR'.ne'
    have hv : D.R₀ * D.vStar ≤ D.R₀ := mul_le_of_le_one_right hR hc.v_le
    linarith only [hr, hv, hU]
  refine self_mean_optimum hW'.le (le_trans (by norm_num) hW.le) hd0
    (add_nonneg (hc.q_nonneg 2) hU) h8 he ?_
  intro σ hσ
  have hgc := self_scalar_comparison hu hF hs0 ht ht' hz' (by norm_num : (0 : ℝ) < 69.5)
    (isLinearBound_self hu hs ht ht') (by norm_num : 0 < β) (by norm_num : 0 ≤ γ)
    hem hd' hC (by norm_num : (0 : ℝ) < 6.3) hσ
    a 1.6 Dm (0.022 * d) hG0 hJ le_rfl (lt_trans (by norm_num) hAf) hDF
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  have hg := hgc hp.1 (lt_trans (by norm_num) hW) hv
  simp only [Dm, JStar, L₀, h₀, sub_self, mul_zero, add_zero] at hg
  exact self_low_finish he hro ho.2 hM hb.2 hp.2 hg

end HarmonicMap
