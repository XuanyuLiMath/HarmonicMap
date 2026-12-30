module

public import HarmonicMap.SixSphere.SelfG12Comparison
public import HarmonicMap.SixSphere.SelfG12EvenSum
public import HarmonicMap.SixSphere.SelfG12Finish
public import HarmonicMap.SixSphere.SelfG12Height
public import HarmonicMap.SixSphere.SelfG12Leading
public import HarmonicMap.SixSphere.SelfG12Variance
public import HarmonicMap.SixSphere.SelfZLinear
public import HarmonicMap.SixSphere.SelfJBounds
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.CoupledScalars

/-!
# Localized comparison with the six-axis rotation (J7)

III.1.20, `main.tex` lines 8908–9246. Combine the estimates at the
same frame and absorb the even sum before rounding the scalar terms.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- (J7) on the interval in which the six-axis comparison is needed. -/
theorem self_j_seven {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.89) (h₆ : 0.53 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.16) (hd : spread x ≤ 0.25)
    (hv : 0.059 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088)
    (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) :
    let z := (sixHarmonics u x).z
    let d := spread x
    let ℓ := x (Fin.last 6)
    let v := d - (1 - ℓ) ^ 2 / 6
    1.60 / (1 - 0.2407 * z) - 1.8689 - 0.00771 * z - 0.0374 * d - 0.104 * v +
      ((0.308 * spreadGain x - 0.0066) * d + 0.486 * v + 0.0538 * ℓ) / z ≤ 0 := by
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
  have hh := self_g_twelve_height hz hz'.le hw hw0.le hd0 hd
  have hm := self_g_twelve_mean_coeff hs.le hs1 hts hz hz'.le he hw hw' hze.le hd0 hd
  dsimp only at hh hm
  rw [hzt, hzW] at hh
  rw [hzW] at hm
  simp only [mul_zero, zero_div, add_zero] at hh hm
  rw [show (0.36 : ℝ) + 0.4 * (2.5 * (2.25 * (1 - 0.57) ^ 2) -
      0.57 * (4.5 - 7.1 * 0.57)) = 0.672741 by norm_num] at hm
  have hxmax : ∀ i, x i ≤ 1.89 := fun i => (hF.antitone (Fin.zero_le i)).trans hX
  have hr := self_g_twelve_variance hx hsum hxmax hs0 hd
  have hem := self_even_mean_le_small hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hd.trans (by norm_num))
  have hlin := self_z_linear hu.toIsSmoothLink hu.harmonic hF hs.le hX hmean
  have ht' : D.t ≤ 0.44 := hts.le.trans ((mul_le_of_le_one_left hz hs1).trans hz'.le)
  have hg := self_g_twelve_comparison hu hF hs ht hα hA hA' hX h₆ hl hd hv hv' ht'
    hzmax hZ.le hlin hem hr
  have hev := self_g_twelve_even_sum hu.toIsSmoothLink hu.harmonic hF hs0 ht hd h₆ hX hl hv'
    f hh.1 hh.2
  obtain ⟨-, -, -, -, ho⟩ := even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht
  apply self_g_twelve_leading hz0 hz'.le hd0
  exact self_g_twelve_finish hh.1 hm ho he hev hg

end HarmonicMap
