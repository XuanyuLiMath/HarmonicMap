module

public import HarmonicMap.SixSphere.SelfG15Comparison
public import HarmonicMap.SixSphere.SelfG15EvenSum
public import HarmonicMap.SixSphere.SelfG15Finish
public import HarmonicMap.SixSphere.SelfG15Height
public import HarmonicMap.SixSphere.SelfG15Leading
public import HarmonicMap.SixSphere.SelfG15Variance
public import HarmonicMap.SixSphere.SelfZLinear
public import HarmonicMap.SixSphere.SelfJBounds
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.CoupledScalars

/-!
# Localized comparison with the six-axis rotation (J10)

III.1.23, `main.tex` lines 9527–9750. Combine the estimates at the
same frame and absorb the even sum before rounding the scalar terms.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- (J10) on the interval in which the six-axis comparison is needed. -/
theorem self_j_ten {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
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
    (hw0 : (sixHarmonics u x).w < 0.066) :
    let D := sixHarmonics u x
    let z := D.z
    let d := spread x
    let ℓ := x (Fin.last 6)
    let v := d - (1 - ℓ) ^ 2 / 6
    1.60 / (1 - 0.2407 * z) - 1.8731 - 0.00771 * z - 0.0374 * d - 0.090 * v +
      ((0.308 * spreadGain x - 0.0066) * d + 0.421 * v + 0.077 * ℓ) / z +
      ((0.83 - 0.28 * Real.sqrt (v / 0.059) + 3.1 * (D.θ - 0.147) +
        0.80 * (0.388 - z)) * D.q 2 + 0.80 * D.U + 3.2 * D.eStar + 0.10 * D.rOdd) ≤ 0 := by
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
  have hem := self_even_mean_le_small hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hd.trans (by norm_num))
  have hlin := self_z_linear hu.toIsSmoothLink hu.harmonic hF
    (le_trans (by norm_num) hs.le) (hX.trans (by norm_num)) hmean
  have ht' : D.t ≤ 0.44 :=
    hts.le.trans ((mul_le_of_le_one_left hz hs1).trans (hz'.le.trans (by norm_num)))
  have hg := self_g_fifteen_comparison hu hF hs ht hα hA hA' hX h₆ hl hd hv hv' ht'
    hzmax hZ.le hlin hem hr
  have hev := self_g_fifteen_even_sum hu.toIsSmoothLink hu.harmonic hF hs0 ht hd h₆ hX hl hv'
    f hz'.le hh.1 hh.2
  obtain ⟨-, -, -, -, ho⟩ := even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht
  apply self_g_fifteen_leading hz0 hz'.le hd0
  exact self_g_fifteen_finish hh.1 hm ho he hev hg

end HarmonicMap
