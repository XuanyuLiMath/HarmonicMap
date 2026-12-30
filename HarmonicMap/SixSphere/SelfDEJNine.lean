module

public import HarmonicMap.SixSphere.SelfDECollect
public import HarmonicMap.SixSphere.SelfDEEven
public import HarmonicMap.SixSphere.SelfDEHeight
public import HarmonicMap.SixSphere.SelfDEMean
public import HarmonicMap.SixSphere.SelfDEScalar
public import HarmonicMap.SixSphere.SelfG14Leading
public import HarmonicMap.SixSphere.SelfG14Reserve
public import HarmonicMap.SixSphere.SelfG14Variance
public import HarmonicMap.SixSphere.SelfG12Inverse
public import HarmonicMap.SixSphere.SelfJBounds
public import HarmonicMap.SixSphere.SelfZLinear
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.CoupledScalars
import HarmonicMap.SixSphere.EvenSums

/-!
# The refined version of (J9)

III.3A.1, `main.tex` lines 11845–11885. Keep the quadratic coupling,
the off-diagonal correction and the improved mean coefficient.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The normalized inequality before the displacement tangent. -/
theorem self_de_j_nine {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.226) (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5)
    {v ℓ : ℝ} (hv₀ : 0 ≤ v) (hl₀ : 0 ≤ ℓ)
    (hw0 : (sixHarmonics u x).w + 0.29 * v + 0.060 * ℓ ≤ 0.044)
    (off : ℝ)
    (hem : 14 * ‖weightedEvenMean u‖ ^ 2 ≤
      1.2 * ((sixHarmonics u x).θ * ((linkEnergy u - 6) * (sixHarmonics u x).q 2) -
        (linkEnergy u - 6) * off) +
        0.265 * spread x * ((linkEnergy u - 6) * (sixHarmonics u x).U)) :
    let D := sixHarmonics u x
    let z := D.z
    let d := spread x
    2.72 / (1 - 0.2407 * z) - 2.6652 - 0.0141 * z - 0.0489 * d +
      (-0.6605 + 0.308 * spreadGain x + 0.098 * pairRatio x) * d / z +
      0.70 * D.rOdd + selfDECost (selfDEHeight z D.w d) D.θ off (D.N 2) D.q +
      (4.94 + 17.11 * v + 3.54 * ℓ) * D.eStar ≤ 0 := by
  let D := sixHarmonics u x
  let d := spread x
  let β : ℝ := 0.68
  let γ : ℝ := 0
  let a : ℝ := 0.59
  let h₀ := a * (4.5 - 7.1 * a)
  let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
  let G := 0.36 + 3 * γ / 11 + β * T
  let L₀ := β * a ^ 2
  let JStar := 18 * β * h₀
  let Dm := (110 * L₀ + 5 * JStar) / 7
  let W := 52.5 * L₀ + 16 * G + 135 / 11 * (0.44 + 2 * γ)
  obtain ⟨hs0, hz, hzmax, hZ0, he, hR, -, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink (lt_trans (by norm_num) hs) ht
      (hZ.trans (by norm_num))
  have hz0 : 0 < D.z := div_pos (sub_pos.mpr ht) hs0
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ 0.044 := by linarith only [hw0, hv₀, hl₀]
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
  have hh := self_de_height hz hz'.le hw hw' hd0 hd
  have hm := self_de_mean_coeff hs.le hs1 hts hz hz'.le he hw hw0 hv₀ hl₀ hd0 hd
  dsimp only at hh hm
  rw [hzt, hzW] at hh
  rw [hzW] at hm
  have hb := self_de_even hu.toIsSmoothLink hu.harmonic hF hs0 ht hX h₆ hd hh.1.le off
  have hl := self_g_fourteen_leading (J := 7 / 11 + 14 / 99 *
    ((∑ i, x i * (x i - 1) ^ 2) / (7 * d))) hz0 (hz'.le.trans (by norm_num))
      hd0 hd (self_pair_ratio_nonneg hx)
  obtain ⟨hAf, hDF, hD₀, hRC⟩ :=
    self_g_fourteen_reserve (s := D.s) hZ0 hZ.le hR hc.v_nonneg hc.v_le
  have hx' : ∀ i, x i ≤ 1.89 := fun i =>
    (hF.antitone (Fin.zero_le i)).trans (hX.trans (by norm_num))
  have hC := self_g_twelve_inverse hsum hs.le (fun i => ⟨hx i, hx' i⟩) (hd.trans (by norm_num))
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  have hv := self_g_fourteen_variance hx hsum hx' hs0 hd
  have hV : W ^ 2 * (0.0136 * d) / (4 * 7) ≤ 0.113 := by
    rw [div_le_iff₀ (by norm_num)]
    dsimp only [W, G, L₀, T, h₀, β, γ, a]
    linarith only [hd]
  have hJJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hG : 0 ≤ G := by norm_num [G, β, γ, T, h₀, a]
  have hW : 0 < W := by norm_num [W, L₀, G, β, γ, T, h₀, a]
  have hD : 0.8 * Dm ≤ Dm := by norm_num [Dm, JStar, h₀, L₀, a, β]
  have hgc := self_de_scalar_comparison hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 61.5)
    (self_z_linear hu.toIsSmoothLink hu.harmonic hF hs.le (hx' 0) hmean)
    (by norm_num : 0 < β) (by norm_num [γ] : 0 ≤ γ) off hem hd' hC
    (by norm_num : (0 : ℝ) < 18) (by norm_num : (0 : ℝ) < 7)
    a 1.5 (0.8 * Dm) (0.0136 * d) hG hJJ hD hAf hDF hD₀ hW hv
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  have hU := (self_even_mass_cost hc).1
  dsimp only at hgc hb hl
  simp only [W, G, γ, mul_zero, zero_mul, zero_div, add_zero] at hh hm hgc hb hl hRC hV
  have h := self_de_collect (R := D.R₀) he hro hh.1.le hX rfl (hc.q_nonneg 2) hU
    hV hl hm hb hRC hgc
  dsimp only [selfDEHeight]
  unfold spreadGain
  rw [hzt, hzW]
  linarith only [h]

end HarmonicMap
