module

public import HarmonicMap.SixSphere.SelfZComparison
public import HarmonicMap.SixSphere.SelfZEvenSum
public import HarmonicMap.SixSphere.SelfZLeading
public import HarmonicMap.SixSphere.SelfZLinear
public import HarmonicMap.SixSphere.SelfZHeight
public import HarmonicMap.SixSphere.SelfZVariance
public import HarmonicMap.SixSphere.SelfJBounds
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.CoupledScalars

/-!
# The third comparison in the matched singular frame

III.1.13, `main.tex` lines 7545–7848. Apply positive diagonal variations
supported on the small axes. The same proof records the stronger
coefficients available for a single nonzero correction.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem z_finish {z d A R X M Y P o ro m E Q q b U T N Z B F H : ℝ}
    (he : 0 ≤ E) (hr : 0 ≤ ro) (hR : R = 1 + 6 * E)
    (hH : 0.52426 ≤ H) (hX : X ≤ 1.89)
    (ho : o = H - 0.10 + 0.02 - 13 / 44 * (0.44 + 2 * 0.02) * (X - 1))
    (hm : 7.32 ≤ m)
    (hl : 1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
      (0.0023 + 0.308 * A) * d / z - 0.0375 * d ≤ M - F - 0.005)
    (hb : 0 ≤ (Q - 0.75) * q - (b + 1.31) * U + T + N)
    (hg : M + o * ro + ((m - 7.126) * E - 0.005 * R + (Q - 0.75) * q -
      (b + 1.31) * U + T + N) + (Y + Z + 0.073 * (d * P)) / z + B ≤ F) :
    1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
      (0.0023 + 0.308 * A + 0.073 * P) * d / z - 0.0375 * d + (Y + Z) / z + B ≤ 0 := by
  have h₁ : 0 ≤ o := by linarith only [ho, hH, hX]
  simp only [div_eq_mul_inv] at hl hg ⊢
  linarith only [hl, hg, hb, mul_nonneg h₁ hr, hR, mul_le_mul_of_nonneg_right hm he, he]

/-- Stated once for its uses here and in `SelfJFour`. -/
theorem self_z_theta {x : Fin 7 → ℝ} (hx : ∀ i, x i ≤ 1.89) :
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

/-- (J3) retaining the diagonal gain in III.1.17, lines 8554–8560 of `main.tex`.
The leading constant and the pair coefficient are those of (J3). -/
theorem self_j_three_refined {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.30) (hz' : (sixHarmonics u x).z < 0.44)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    {p : Fin 7 → ℝ} (hmono : ∀ i j, x j ≤ x i → p i ≤ p j)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 0.22) (hp0 : ∀ i, 1 < x i → p i = 0)
    (hS : ∑ i, x i * p i ≤ 0.05) (hT : ∑ i, x i * p i ^ 2 ≤ 0.007)
    {A B C : ℝ}
    (hcase : (A = 1.631 ∧ B = 1.435 ∧ C = 0.476) ∨ (A = 1.731 ∧ B = 1.13 ∧ C = 0.575 ∧
      ∃ i, ∀ j, j ≠ i → p j = 0)) :
    let z := (sixHarmonics u x).z
    let S := ∑ i, x i * p i
    let T := ∑ i, x i * p i ^ 2
    let Z := ∑ i, ((1 - x i) * (1.14 + 0.176 / (1 + x i)) * (x i * p i) -
      (1.731 + A * x i) * (x i * p i ^ 2))
    1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
      (0.0023 + 0.308 * spreadGain x + 0.073 * pairRatio x) * spread x / z -
      0.0375 * spread x + (C * S ^ 2 + Z) / z +
      ((0.293 + 0.255 * z) * S - (B + 0.139) * T) ≤ 0 := by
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
  have hl := self_z_leading hz0 hz'.le hd0 (self_z_theta hx')
  have hb := self_z_even_sum hu.toIsSmoothLink hu.harmonic hF hs0 ht hX.le hd hh.1 hh.2
  let U : TestCoeffs := ⟨6, 0.58, 1 - 0.58, 1.6, 0, 391 / 261, p⟩
  have hg := self_z_comparison hu hF hs ht ht' hzmax hZ.le hlin hem hC he' hw' hA U
    rfl rfl rfl hp hp' hp0 hS hT hd hmono (A' := A) (B' := B) (C' := C) hcase hv
  have h := z_finish (R := D.R₀) (A := spreadGain x) (P := pairRatio x) he hro rfl hh.1 hX.le
    rfl hm hl hb hg
  have hζ : D.z ≤ min 0.44 (D.t / 0.932) := by
    refine le_min hz'.le ((le_div_iff₀ (by norm_num)).mpr ?_)
    rw [hts]
    change 0.932 < D.s at hs
    linarith only [mul_le_mul_of_nonneg_right hs.le hz]
  have hS₀ := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hx i) (hp i)
  refine le_trans ?_ h
  apply add_le_add_right
  exact sub_le_sub (mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hζ (by norm_num : (0 : ℝ) ≤ 0.255)) _) hS₀) le_rfl

/-- **(J3)** with both the general coefficients and the refinement for one axis. -/
theorem self_j_three {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.30) (hz' : (sixHarmonics u x).z < 0.44)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    {p : Fin 7 → ℝ} (hmono : ∀ i j, x j ≤ x i → p i ≤ p j)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 0.22) (hp0 : ∀ i, 1 < x i → p i = 0)
    (hS : ∑ i, x i * p i ≤ 0.05) (hT : ∑ i, x i * p i ^ 2 ≤ 0.007)
    {A B C : ℝ}
    (hcase : (A = 1.631 ∧ B = 1.435 ∧ C = 0.476) ∨ (A = 1.731 ∧ B = 1.13 ∧ C = 0.575 ∧
      ∃ i, ∀ j, j ≠ i → p j = 0)) :
    let z := (sixHarmonics u x).z
    let S := ∑ i, x i * p i
    let T := ∑ i, x i * p i ^ 2
    let Z := ∑ i, ((1 - x i) * (1.14 + 0.176 / (1 + x i)) * (x i * p i) -
      (1.731 + A * x i) * (x i * p i ^ 2))
    1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
      (0.0023 + 0.308 * spreadGain x + 0.073 * pairRatio x) * spread x / z -
      0.0375 * spread x + (C * S ^ 2 + Z) / z + (0.230 * S - B * T) ≤ 0 := by
  intro z S T Z
  have h := self_j_three_refined hu hF hA hs ht ht' hZ hd hz' he' hze hw0 hX
    hmono hp hp' hp0 hS hT hcase
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have hz : 0 ≤ z := (div_pos (sub_pos.mpr ht) hs0).le
  have hx := (frame_facts hF hs0).1
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hp i)
  have hST : T ≤ 0.22 * S := by
    unfold S T
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_right (hp' i) (mul_nonneg (hx i) (hp i))]
  refine le_trans ?_ h
  apply add_le_add_right
  change 0.230 * S - B * T ≤ (0.293 + 0.255 * z) * S - (B + 0.139) * T
  linarith only [hST, hS₀, mul_nonneg hz hS₀]

end HarmonicMap
