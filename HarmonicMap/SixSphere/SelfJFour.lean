module

public import HarmonicMap.SixSphere.SelfCenteredComparison
public import HarmonicMap.SixSphere.SelfCenteredEvenSum
public import HarmonicMap.SixSphere.SelfZLeading
public import HarmonicMap.SixSphere.SelfZLinear
public import HarmonicMap.SixSphere.SelfZHeight
public import HarmonicMap.SixSphere.SelfZVariance
public import HarmonicMap.SixSphere.SelfJBounds
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.CoupledScalars

/-!
# The centered comparison on the first six axes

III.1.14–15, `main.tex` lines 7852–8036 and 8138–8148. Use the
uniform pair-ratio bound .62 in the term containing the first six axes.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem centered_finish {z d A R X M P o ro m E Q q b U T N Z Z' Z'' B F H θ : ℝ}
    (he : 0 ≤ E) (hr : 0 ≤ ro) (hq : 0 ≤ q) (hR : R = 1 + 6 * E)
    (hH : 0.52426 ≤ H) (hX : X ≤ 1.89)
    (ho : o = H - 0.10 + 0.02 - 13 / 44 * (0.44 + 2 * 0.02) * (X - 1))
    (hm : 7.32 ≤ m)
    (hl : 1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
      (0.0023 + 0.308 * A) * d / z - 0.0375 * d ≤ M - F - 0.005)
    (hb : 0 ≤ (Q - (0.783 + 0.116 * θ)) * q - (b + 2.26) * U + T + N)
    (hg : M + o * ro + ((m - 7.25) * E - 0.0054 * R + (Q - (0.782 + 0.116 * θ)) * q -
      (b + 2.26) * U + T + N) + (0.055 * (d * P) + Z - Z' + Z'') / z - B ≤ F) :
    1.6 / (1 - 0.2407 * z) - 1.8787 - 0.008 * z +
      (0.0023 + 0.308 * A + 0.055 * P) * d / z - 0.0375 * d + (Z - Z' + Z'') / z - B ≤ 0 := by
  have h₁ : 0 ≤ o := by linarith only [ho, hH, hX]
  simp only [div_eq_mul_inv] at hl hg ⊢
  linarith only [hl, hg, hb, hq, mul_nonneg h₁ hr, hR, mul_le_mul_of_nonneg_right hm he, he]

private theorem centered_theta {x : Fin 7 → ℝ} (hx : ∀ i, x i ≤ 1.89) :
    7 / 11 + 14 / 99 * ((∑ i, x i * (x i - 1) ^ 2) / (7 * spread x)) ≤
      7 / 11 + 14 / 99 * 1.89 := by
  have hd := spread_nonneg x
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases hd.eq_or_lt with h | h
  · rw [← h, mul_zero, div_zero]
    norm_num
  rw [div_le_iff₀ (by positivity), spread, mul_div_cancel₀ _ (by norm_num : (7 : ℝ) ≠ 0),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)

/-- **(J4)** in the form used for (G8), with the .62 bound on pairs
among the first six axes. -/
theorem self_j_four {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.30) (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    {p : Fin 7 → ℝ}
    (hp : ∀ i, -0.026 ≤ p i) (hp' : ∀ i, p i ≤ 0.10)
    (h₆ : 0.45 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.20) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp₆ : ∀ i : Fin 6, p i.castSucc = -τ * (x i.castSucc - (7 - x (Fin.last 6)) / 6) /
      x i.castSucc) (hp₇ : p (Fin.last 6) = 0)
    (hP : ∑ i, max (x i * p i) 0 ≤ 0.065)
    (hm' : τ * ((7 - x (Fin.last 6)) / 6 - x 5) ≤ 0.045)
    (hT : ∑ i, x i * p i ^ 2 ≤ 0.00475) :
    let l := x (Fin.last 6)
    let y := (7 - l) / 6
    let vs := spread x - (1 - l) ^ 2 / 6
    let r' := fun i : Fin 6 => x i.castSucc - y
    let Lpos := ∑ i, max (r' i) 0
    let Bpos := ∑ i, max (r' i) 0 ^ 2
    let z := (sixHarmonics u x).z
    let T := ∑ i, x i * p i ^ 2
    let Z := (8.30 * τ - 11.42 * τ ^ 2 + 0.015 * 0.62) * vs - 1.69 * T +
      0.308 * τ * (Bpos + (y - 1) * Lpos)
    1.6 / (1 - 0.2407 * z) - 1.8787 - 0.008 * z +
      (0.0023 + 0.308 * spreadGain x + 0.055 * pairRatio x) * spread x / z -
      0.0375 * spread x + Z / z -
        (τ * (0.585 * Lpos + 0.13 * (y - x 5)) + 1.58 * T) ≤ 0 := by
  let D := sixHarmonics u x
  let d := spread x
  let a : ℝ := 0.58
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
  have hh := self_z_height hz hz'.le hw hw0.le hd0 hd
  have hm := self_z_mean_coeff hs.le hs1 hts hz hz'.le he hw hw' hze.le hd0 hd
  dsimp only at hh hm
  rw [hzt, hzW] at hh
  rw [hzW] at hm
  have hx' : ∀ i, x i ≤ 1.89 := fun i => (hF.antitone (Fin.zero_le i)).trans hX.le
  have hC := self_j_inverse hx hsum (fun i => (hx' i).trans (by norm_num))
    (le_trans (by norm_num) hs.le) (hd.trans (by norm_num))
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  obtain ⟨hlo, hhi⟩ := (angular_inverse_estimates_wide hu.toIsSmoothLink hu.harmonic hF
    hs0 ht hd').1
  obtain ⟨hr, hr'⟩ := self_z_radius hs0 (lengthMean_pos hF hs0) (lengthMean_mem hF hs0).2.2
    (hd.trans (by norm_num)) hlo hhi
  have hv := self_z_variance hx hsum hx' hd _ hr.le hr'.le
  have hem := self_even_mean_le_small hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hd.trans (by norm_num))
  have hlin := self_z_linear hu.toIsSmoothLink hu.harmonic hF hs.le hX.le hmean
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  have hlead := self_z_leading hz0 hz'.le hd0 (centered_theta hx')
  have hb := self_centered_even_sum hu.toIsSmoothLink hu.harmonic hF hs0 ht hX.le hd h₆ hl hh.1 hh.2
  let U : TestCoeffs := ⟨6, 0.58, 1 - 0.58, 1.6, 0, 391 / 261, p⟩
  have hg := self_centered_comparison hu hF hs ht ht' hzmax hZ.le hlin hem hC hA U
    rfl rfl rfl hX.le hp hp' h₆ hl hτ hp₆ hp₇ hP hm' hT hd hv
  have hq := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.1 2
  exact centered_finish (R := D.R₀) (A := spreadGain x) (P := pairRatio x)
    he hro hq rfl hh.1 hX.le rfl hm hlead hb hg

end HarmonicMap
