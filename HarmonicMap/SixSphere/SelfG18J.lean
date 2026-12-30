module

public import HarmonicMap.SixSphere.SelfG18Comparison
public import HarmonicMap.SixSphere.SelfG18EvenSum
public import HarmonicMap.SixSphere.SelfG18EMOdd
public import HarmonicMap.SixSphere.SelfG15Height
public import HarmonicMap.SixSphere.SelfG15Leading
public import HarmonicMap.SixSphere.SelfG15Variance
public import HarmonicMap.SixSphere.SelfZLinear
public import HarmonicMap.SixSphere.SelfJBounds
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.CoupledScalars

/-!
# The localized comparison with the mixed term retained

III.1.26, `main.tex` lines 10158–10240. The costs saved by the
two reflection projections cancel against the mixed degree-two gains.
-/

open Metric MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The mean and the height pay the varying projection loss and the odd charge. -/
private theorem g_eighteen_finish {H ro m E X Y T A K F L R v C C' g : ℝ}
    (hH : 0.5166 ≤ H) (hm : 9.57 ≤ m) (ho : 0 ≤ ro) (he : 0 ≤ E)
    (hev : C - g + C' ≤ X - Y + T + A + 0.30 * K - 0.893 * F)
    (h : L + (H - 0.4166) * ro +
      ((m - 5.617) * E - 0.0076 * (1 + 6 * E) + X - Y + T + A) +
        0.30 * K - 0.893 * F + R - 0.090 * v - 0.0023 + g ≤ 0.66) :
    L - 0.0076 + R - 0.090 * v - 0.0023 + (C + C' + 3.2 * E + 0.10 * ro) ≤ 0.66 := by
  linarith only [hev, h, he, mul_le_mul_of_nonneg_right hm he,
    mul_le_mul_of_nonneg_right hH ho]

/-- Refined (J10) on the interval in which the six-axis comparison is needed. -/
theorem self_g_eighteen_j {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (hZ : (sixHarmonics u x).Z₀ < 0.448)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.066)
    {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {S : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (heR : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : 𝓛, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(S φ) =ᵐ[μ] fun ξ => g (R ξ))
    (hS : Function.Involutive S)
    (hmS : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ)) :
    let D := sixHarmonics u x
    let z := D.z
    let d := spread x
    let ℓ := x (Fin.last 6)
    let v := d - (1 - ℓ) ^ 2 / 6
    let P := fun i => harmonicProj 6 2 (fun ξ => ⟪u ξ, f i⟫)
    let M := ∑ i, ‖(2 : ℝ)⁻¹ • (P i - S (P i))‖ ^ 2
    1.60 / (1 - 0.2407 * z) - 1.8731 - 0.00771 * z - 0.0374 * d - 0.090 * v +
      ((0.308 * spreadGain x - 0.0066) * d + 0.421 * v + 0.077 * ℓ) / z +
      ((0.55 + 2.41 * ℓ) * (D.q 2 - M / D.t) +
        (4.41 - 2.19 * Real.sqrt (v / 0.059) + 2.84 * ℓ) * (M / D.t) +
        0.80 * D.U + 3.2 * D.eStar + 0.10 * D.rOdd) ≤ 0 := by
  let D := sixHarmonics u x
  let d := spread x
  let a : ℝ := 0.57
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
  have hh := self_g_fifteen_height hz hz'.le hw hw0.le hd0 hd
  have hm := self_g_fifteen_mean_coeff hs.le hs1 hts hz hz'.le he hw hw' hze.le hd0 hd
  dsimp only at hh hm
  rw [hzt, hzW] at hh
  rw [hzW] at hm
  simp only [mul_zero, zero_div, add_zero] at hh hm
  rw [show (0.36 : ℝ) + 0.4 * (2.5 * (2.25 * (1 - 0.57) ^ 2) -
      0.57 * (4.5 - 7.1 * 0.57)) = 0.672741 by norm_num] at hm
  have hxmax : ∀ i, x i ≤ 1.754 := fun i => (hF.antitone (Fin.zero_le i)).trans hX
  have hr := self_g_fifteen_variance hx hsum hxmax hs0 hd
  have h₀ := self_reflection_constants ha
  have htS := self_flip_degree e hS h₀ hmS
  have hem := self_g_eighteen_em_odd hu.toIsSmoothLink hF hs0 ht heR ha
    (htS 2).1 (htS 1).2.2 f (hd.trans (by norm_num))
  have hlin := self_z_linear hu.toIsSmoothLink hu.harmonic hF
    (le_trans (by norm_num) hs.le) (hX.trans (by norm_num)) hmean
  have ht' : D.t ≤ 0.44 :=
    hts.le.trans ((mul_le_of_le_one_left hz hs1).trans (hz'.le.trans (by norm_num)))
  have hg := self_g_eighteen_comparison hu hF hs ht hα hA hA' hX h₆ hl hd hv hv' ht'
    hzmax hZ.le hlin heR ha (htS 2).2.1 _ hem hr
  have hev := self_g_eighteen_even_sum hu.toIsSmoothLink hu.harmonic hF hs0 ht hd h₆ hX hl hv'
    f hz'.le hS h₀ hmS hv hh.1 hh.2
  obtain ⟨-, -, -, -, ho⟩ := even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht
  apply self_g_fifteen_leading hz0 hz'.le hd0
  exact g_eighteen_finish hh.1 hm ho he hev hg

end HarmonicMap
