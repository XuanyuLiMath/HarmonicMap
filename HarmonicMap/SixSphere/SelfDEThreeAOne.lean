module

public import HarmonicMap.SixSphere.SelfDEJNine
public import HarmonicMap.SixSphere.SelfDEScale
public import HarmonicMap.SixSphere.SelfDEEMOff
public import HarmonicMap.SixSphere.SelfDETangent
public import HarmonicMap.SixSphere.SelfG15SharpRatio
import HarmonicMap.SixSphere.AngularFrame

/-!
# The retained spherical comparison (3A.1)

III.3A.1, `main.tex` lines 11794–11885. The quadratic splitting here
uses the unscaled matrices of the smooth link, in the same singular frame.
-/

open Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

variable {u : 𝔼 → 𝔼}

/-- **(3A.1)** in units of the original degree masses. -/
theorem self_de_three_a_one (hu : IsStableLink 6 6 u)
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
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let l := D.s * ℓ
    let H := selfDEHeight D.z D.w (spread x)
    let W := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪T α (e i), e j⟫ ^ 2
    let L := selfDECost H D.θ W (weightedPair u 2) (degreeMass u)
    (4.94 + 17.11 * v + 3.54 * ℓ) * D.B + L + 0.70 * (D.t * D.rOdd) ≤
      D.s * (0.096084 + D.z * (2.67335 + 0.0141 * D.z - 2.72 / (1 - 0.2407 * D.z))) +
        0.467 * D.s * v - 0.202 * l := by
  intro D ℓ v l H W L
  have hs₀ : 0 < D.s := lt_trans (by norm_num) hs
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  have hz : 0 < D.z := div_pos ht₀ hs₀
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs₀
  have hR := self_g_fifteen_sharp_ratio hF.antitone hsum (hx _) hl hv'.le
  have hem := self_de_em_off hu.toIsSmoothLink hF hs₀ ht hT (hd.trans (by norm_num))
  have hmul : (linkEnergy u - 6) * (W / D.t) = W := mul_div_cancel₀ W ht₀.ne'
  have hj := self_de_j_nine hu hF hs ht ht' hZ hd hz' hze hX h₆ hv (hx _) hw
    (W / D.t) (by rw [hmul]; exact hem)
  have ht₁ : D.t = D.s * D.z := (mul_div_cancel₀ D.t hs₀.ne').symm
  have hb : D.t * D.eStar = D.B := mul_div_cancel₀ D.B ht₀.ne'
  exact self_de_tangent hs₀ ht₁ hz hz'.le (spread_nonneg x) (hx _) hl rfl hv hR hb
    (self_de_scale (x := x) ht H W) hj

end HarmonicMap
