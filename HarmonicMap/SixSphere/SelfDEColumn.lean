module

public import HarmonicMap.SixSphere.SelfDE
public import HarmonicMap.SixSphere.SelfDEFLFour
public import HarmonicMap.SixSphere.SelfDELower
public import HarmonicMap.SixSphere.SelfG16Displacement
import HarmonicMap.SixSphere.AngularFrame

/-!
# The seventh-column consequence of the retained comparison

III.3A.1, `main.tex` lines 11887–11920. Use ℒ ≥ .82 n₂, retain the
mean and apply the displacement bound before returning to the mass units.
-/

open Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

variable {u : 𝔼 → 𝔼}

/-- **(FL4)** for the seventh column of the singular frame. -/
theorem self_de_column (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.226) (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    {T : Fin 7 → 𝔼 →L[ℝ] 𝔼} {h : Fin 7 → 𝔼 → ℝ}
    (hT : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (T α) (h α)) :
    let D := sixHarmonics u x
    let l := D.s * x (Fin.last 6)
    let δJ : ℝ := 9 / 4
    let Λ := 5 - δJ * 0.68 / (1 + 0.10 / 4)
    let cG := Λ ^ 2 / (1.1 * δJ)
    cG * (1 / 7 + D.t / 2 + 5 * l / 7) + 12.5 * (1 - D.s) + (5 / 7 + 1.25) * l <
      1.953 + 4.22 * l - 16.5 * D.B := by
  intro D l δJ Λ cG
  let ℓ := x (Fin.last 6)
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let H := selfDEHeight D.z D.w (spread x)
  let W := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪T α (e i), e j⟫ ^ 2
  let L := selfDECost H D.θ W (weightedPair u 2) (degreeMass u)
  have hs₀ : 0 < D.s := lt_trans (by norm_num) hs
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  have hz : 0 < D.z := div_pos ht₀ hs₀
  obtain ⟨hx, -, -⟩ := frame_facts hF hs₀
  have hℓ : 0 ≤ ℓ := hx _
  have hv₀ : 0 ≤ v := hv
  have hw₁ : D.w ≤ 0.044 := by linarith only [hℓ, hv, hw]
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs₁ : D.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  have hw₀ : 0 ≤ D.w := div_nonneg (sub_nonneg.mpr hs₁) hs₀.le
  have hH : 0.9045 < H ∧ H < 0.995 := by
    simpa only [H, selfDEHeight, mul_zero, zero_div, add_zero] using
      self_de_height hz.le hz'.le hw₀ hw₁ (spread_nonneg x) hd
  have hW : 0 ≤ W := by
    exact mul_nonneg (by norm_num) (sum_nonneg fun α _ => sum_nonneg fun i _ =>
      mul_nonneg (hx i) (sum_nonneg fun j _ => sq_nonneg _))
  have hL : 0.82 * degreeMass u 2 ≤ L :=
    self_de_lower hu.toIsSmoothLink hF hs₀ ht hX hd hl hv hv'.le hH.1.le hH.2.le hW
  have h : (9.386 + 32.5 * v + 6.72 * ℓ) * D.B + 1.9 * L +
      (D.t + 1.9 * (0.70 * (D.t * D.rOdd))) ≤
        0.3393 * D.s + 0.8873 * D.s * v - 0.3838 * l :=
    self_de_budget hu hF hs ht ht' hZ hd hz' hze hX h₆ hl hv hv' hw hT
  have hB : 0 ≤ D.B := sq_nonneg _
  have hr : 0 ≤ D.rOdd := (even_degree_identity (x := x) hu.toIsSmoothLink hs₀ ht).2.2.2.2
  have ht₁ : D.s * D.z = D.t := mul_div_cancel₀ D.t hs₀.ne'
  have hb : D.s * (D.z * D.eStar) = D.B := by
    rw [← mul_assoc, ht₁]
    exact mul_div_cancel₀ D.B ht₀.ne'
  have hq : D.s * (D.z * D.q 2) = degreeMass u 2 := by
    rw [← mul_assoc, ht₁]
    exact mul_div_cancel₀ _ ht₀.ne'
  have hfin : D.z ≤ 0.3393 + 0.8873 * v - 0.3838 * ℓ - 9.386 * (D.z * D.eStar) -
      1.55 * (D.z * D.q 2) := by
    apply le_of_mul_le_mul_left _ hs₀
    have hbell : l = D.s * ℓ := rfl
    linarith only [h, hbell, hL, ht₁, hb, hq, hn 2, mul_nonneg ht₀.le hr,
      mul_nonneg hv₀ hB, mul_nonneg hℓ hB]
  have hsw : D.s * D.w = 1 - D.s := mul_div_cancel₀ _ hs₀.ne'
  have hc : cG ≤ 4.971 := self_de_c_g.le
  have he := self_g_sixteen_energy hu.toIsSmoothLink x hs₀ ht
  have hf := self_de_fl_four (q := D.z * D.q 2) hs₀ hz.le hw₀ hv hv' hℓ
    (mul_nonneg hz.le (show 0 ≤ D.eStar from div_nonneg hB ht₀.le))
    hc hsw hw (by linarith only [he]) hfin
  dsimp only at hf
  rw [ht₁, hb] at hf
  exact hf

end HarmonicMap
