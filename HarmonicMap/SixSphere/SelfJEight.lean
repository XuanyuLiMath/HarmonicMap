module

public import HarmonicMap.SixSphere.SelfG13Comparison
public import HarmonicMap.SixSphere.SelfG13EvenSum
public import HarmonicMap.SixSphere.SelfG13Finish
public import HarmonicMap.SixSphere.SelfStressHeight
public import HarmonicMap.SixSphere.SelfG13Leading
public import HarmonicMap.SixSphere.SelfStressShift
public import HarmonicMap.SixSphere.SelfG13Variance
public import HarmonicMap.SixSphere.SelfZLinear
public import HarmonicMap.SixSphere.SelfJBounds
public import HarmonicMap.SixSphere.SelfG13Frame
public import HarmonicMap.SixSphere.SelfG13Inverse
public import HarmonicMap.SixSphere.SelfG13Mass
public import HarmonicMap.SixSphere.SelfG13Theta
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.CoupledScalars

/-!
# Improved comparison near the least axis (J8)

III.1.21, `main.tex` lines 9263–9386. Use the new stress estimates
with the incident pairs and retain the full correction mass.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The pointwise form of (J8) before maximizing in z, with the last-axis pair gain. -/
theorem self_j_eight {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725)
    (hl : 0.10 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) < 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let z := (sixHarmonics u x).z
    let d := spread x
    let T := correctionMass 0.030 x
    let ℓ := x (Fin.last 6)
    let y := (7 - ℓ) / 6
    let n := 0.03 * (1 / y + 1 / ℓ)
    (0.042 + 0.308 * spreadGain x) * d - 2.669 * T +
      ((1 - ℓ) ^ 2 / 6) * (4 * y * ℓ / (y + ℓ) ^ 2) *
        (0.090 + 0.419 * n + 1.72 * n ^ 2) ≤
      z * (1.8142 + 0.0091 * 0.44 + 0.0379 * d + 1.803 * T - 1.7 / (1 - 0.2407 * z)) := by
  let D := sixHarmonics u x
  let d := spread x
  let a : ℝ := 0.60
  obtain ⟨hs0, hz, hzmax, -, he, -, -, hw, hzw, hzt⟩ :=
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
  obtain ⟨hd, h₆, hX, hp, -⟩ := self_g_thirteen_frame hF.antitone hsum hl hl' hv
  have hT := (self_g_thirteen_mass hF.antitone hsum hl hl' hv).2
  have hd' : spread x ≤ 0.25 := hd.le.trans (by norm_num)
  have hx' : ∀ i, 0.10 ≤ x i ∧ x i ≤ 1.754 :=
    fun i => ⟨hl.trans (hF.antitone (Fin.le_last _)),
      (hF.antitone (Fin.zero_le i)).trans hX.le⟩
  have hC := self_g_thirteen_inverse hsum hs.le hx' hd.le
  have hh := self_stress_height hz hz'.le hw hw0.le hd0 (β := 0.425)
    (hmin := 0.57375) (hmax := 0.641) (.inl ⟨rfl, hd', rfl, rfl⟩)
  have hm := self_stress_mean_coeff hs.le hs1 hts hz hz'.le he hw hw0.le hw' hze.le hd0
    (β := 0.425) (τ := 0.030) (κ := 11.8) (mmin := 6.58) (.inl ⟨rfl, rfl, rfl, hd', rfl⟩)
  dsimp only at hh hm
  rw [hzt, hzW] at hh
  rw [hzW] at hm
  have hxmax : ∀ i, x i ≤ 1.89 := fun i => (hx' i).2.trans (by norm_num)
  have hr := self_g_thirteen_variance hx hsum hxmax hs0 hd.le
  have hem := self_even_mean_le_small hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hd'.trans (by norm_num))
  have hlin := self_z_linear hu.toIsSmoothLink hu.harmonic hF hs.le (hxmax 0) hmean
  have hg := self_g_thirteen_comparison hu hF hs ht ht' hzmax hZ.le hlin hem hA
    hl'.le hv.le hC hd.le hx' (fun i => (hp i).1) hT.le hr
  have hθ := self_g_thirteen_theta hu.toIsSmoothLink hF hs0 ht hl hl'.le h₆.le hX.le hd.le hv.le
  have hb := self_g_thirteen_even_sum hu.toIsSmoothLink hu.harmonic hF hs0 ht hX.le hd.le
    hh.1 hh.2 hθ
  have hshift := self_stress_shift hu.toIsSmoothLink hu.harmonic hF hs0
    (0.36 + 0.425 * (0.756 - 7 * 0.030)) (0.425 * 0.60 ^ 2)
    (18 * 0.425 * (0.60 * (4.5 - 7.1 * 0.60))) 0.2008125
  obtain ⟨-, -, -, hq, hro⟩ := even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have h₀ : 2.5 * (2.25 * (1 - (0.60 : ℝ)) ^ 2) - 0.60 * (4.5 - 7.1 * 0.60) = 0.756 := by
    norm_num
  have hF₀ : 4 / (1 - 13 * D.z / 54) - (13.5 + 30 * 0.60 ^ 2) / 18 -
      3.5 * (2.25 * (1 - 0.60) ^ 2) - 0.8 * 0.60 ^ 2 * (1 + 2 * D.z / 27) =
      4 / (1 - 13 * D.z / 54) - 2.898 - 0.576 / 27 * D.z := by ring
  have hF₁ : 4.2 * 0.60 ^ 2 + 0.756 * (1 + D.z / 18) = 2.268 + 0.042 * D.z := by ring
  dsimp only at hg hb hshift
  simp only [mul_zero, zero_mul, zero_div, add_zero, h₀] at hg hb
  rw [hshift, hF₀, hF₁] at hg
  apply self_g_thirteen_leading hz0 hz'.le hd0
  exact self_g_thirteen_finish (R := D.R₀) hX.le hh.1 hm hro he (hq 2) hU
    rfl rfl hb hg

end HarmonicMap
