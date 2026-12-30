module

public import HarmonicMap.SixSphere.SelfEvenThreeCOne
public import HarmonicMap.SixSphere.SelfDEHeight
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.SpreadBasic

/-!
# The even series for the smooth-link comparison

III.3C.2, `main.tex` lines 12469–12533. The height interval follows
from the branch inequalities. The off-diagonal correction is kept in
the same basis as the rotation pairing.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Use the actual height and the off-diagonal term of (3A.2). -/
theorem self_even_applied {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hl : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    (R : Fin 7 → 𝔼 →L[ℝ] 𝔼) :
    let Y := sixHarmonics u x
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    let M := fun j => ∫ ξ, Ξ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ
    let V := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let D := Matrix.diagonal (selfREWeight δ)
    let C := fun j => ∑ r, ⟪selfREField e D (selfREArray δ) (h j) (V j) r, V (j + 2) r⟫
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let F := selfREField e (Matrix.diagonal W) (selfREArray δ) (h 2) (V 2)
    let P := ∑ r, ‖(sphericalHarmonic 6 4).starProjection (F r)‖ ^ 2
    let H := selfDEHeight Y.z Y.w (spread x)
    let U := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪R α (e i), e j⟫ ^ 2
    let n := degreeMass u
    let m := Real.sqrt v
    (1 - m) * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * n (2 * i + 4)) +
      (9.8563 * n 2 + 12.293 * (Y.θ * n 2 - U) + 14.295 * U -
        M 2 - P / (27.636 + 20.5 * m)) - 2 * C 0 ≤
      8 * n 2 + (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
        1.9 * selfDECost H Y.θ U (weightedPair u 2) n
        - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i)) := by
  intro Y ℓ v δ Ξ M V h D C J W F P H U n m
  have hs₀ : 0 < Y.s := hs
  have ht₀ : 0 < Y.t := sub_pos.mpr ht
  have hz : 0 < Y.z := div_pos ht₀ hs₀
  obtain ⟨hx, -, -⟩ := frame_facts hF hs₀
  have hℓ : 0 ≤ ℓ := hx _
  have hw₁ : Y.w ≤ 0.044 := by linarith only [hℓ, hv, hw]
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs₁ : Y.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  have hw₀ : 0 ≤ Y.w := div_nonneg (sub_nonneg.mpr hs₁) hs₀.le
  have hH : 0.9045 < H ∧ H < 0.995 := by
    simpa only [H, selfDEHeight, mul_zero, zero_div, add_zero] using
      self_de_height hz.le hz'.le hw₀ hw₁ (spread_nonneg x) hd
  have hU : 0 ≤ U := by
    exact mul_nonneg (by norm_num) (sum_nonneg fun α _ => sum_nonneg fun i _ =>
      mul_nonneg (hx i) (sum_nonneg fun j _ => sq_nonneg _))
  exact self_even_three_c_one hu.toIsSmoothLink hu.harmonic hF f hs hv hl hv'
    hH.1.le hH.2.le Y.θ U hU

end HarmonicMap
