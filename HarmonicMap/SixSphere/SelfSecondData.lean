module

public import HarmonicMap.SixSphere.SelfNecessary

/-!
# III.1.8. Row II before the chord estimates

The lower estimate for the part independent of the even mass and the
two bounds for the odd coefficient use the same singular frame as (GC).
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem row_two_lower {z d J : ℝ} (hz : 0 < z) (hz' : z ≤ 2.323)
    (hd : 0 ≤ d) (hJ : J ≤ 1.056) :
    let β : ℝ := 0.42
    let γ : ℝ := 0.08
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let F₀ := 4 / (1 - 13 * z / 54) - L / 18 - 3.5 * b₂ - 0.8 * a ^ 2 * (1 + 2 * z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
    1.68 / (1 - 0.2407 * z) - 2.0422 - 0.00782 * z
      + ((0.047 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.03978) * d ≤
      β * F₀ + (0.852 + 0.308 * (21 * d / (9 + 23 * d)) - 0.02 * z - β * F₁
        + γ * (23 / 11 - J - z / 66)) * (d / z) - (0.66 + 14 / 11 * γ) := by
  have hc : 1.68 / (1 - 0.2407 * z) ≤ 0.42 * (4 / (1 - 13 * z / 54)) := by
    rw [← mul_div_assoc, show (0.42 : ℝ) * 4 = 1.68 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz'])
      (by linarith only [hz])
  have hm := div_nonneg hd hz.le
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  have hx (v : ℝ) : (v / z - 0.03978) * d = v * (d / z) - 0.03978 * d := by ring
  dsimp only
  rw [hx]
  linarith only [hc, hz, hd, hm, he, mul_le_mul_of_nonneg_right hJ hm]

/-- The lower bound B₂ and the range of H in row II, including zero spread. -/
theorem self_second_data {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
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
    let B₂ := 1.68 / (1 - 0.2407 * D.z) - 2.0422 - 0.00782 * D.z
      + ((0.047 + 0.308 * (21 * d / (9 + 23 * d))) / D.z - 0.03978) * d
    let y := max 0.60 D.z
    let H₀ := 0.3818 + 0.00558 * y + 0.02509 * max (y / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * y) * min (y / (1 - 8 * y / 27)) 3.858
    B₂ ≤ β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁
      + γ * (23 / 11 - J - D.z / 66)) * D.m - (0.66 + 14 / 11 * γ) ∧
    0.53452 ≤ H ∧ H ≤ 1.4 * H₀ + 0.03978 * d := by
  intro β γ a D r h₀ b₂ T L g F₀ F₁ B Θ J A₀ H d B₂ y H₀
  obtain ⟨hs0, hz, hz', -, he, -, hr, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink hs ht hZ
  have hdI : d ∈ Set.Icc (0 : ℝ) 0.75 := ⟨spread_nonneg x, hd⟩
  have hJ := self_cubic_multiplier (x := x) fun i => (hF.antitone (Fin.zero_le i)).trans hX
  have ho := (self_row_odd_coefficient β γ (t := (sixHarmonics u x).t)
    hz hz' hr hdI.1 (sub_pos.mpr ht).le ht' hX).2 rfl rfl
  rw [hzw] at ho
  refine ⟨row_two_lower (div_pos (sub_pos.mpr ht) hs0) hz'.le hdI.1 hJ, ?_, ?_⟩
  · obtain ⟨hx, -, -⟩ := frame_facts hF hs0
    have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
    have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
    have ha := (self_mean_rows β γ hz hz'.le he hw hw' hdI.1).1
    rw [hzt] at ha
    have hG : 0 ≤ A₀ + β * T := by norm_num [A₀, β, γ, T, b₂, h₀, a]
    apply le_trans _ ho.1.ge
    exact le_trans (by norm_num : (0.53452 : ℝ) ≤ 1.4 * 0.3818)
      ((mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 1.4)).trans
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg hG hdI.1) (by norm_num))))
  · have hw' : D.w ≤ 0.421 := by
      change (1 - firstHarmonicMass u) / firstHarmonicMass u ≤ 0.421
      rw [div_le_iff₀ (show 0 < firstHarmonicMass u from hs0)]
      linarith only [hs]
    have hupp := (self_upper_h β γ hz hz'.le hw hw' (hzt.trans_lt ht') hdI.1).2 rfl rfl
    rw [hzt, ← ho.1] at hupp
    exact hupp

end HarmonicMap
