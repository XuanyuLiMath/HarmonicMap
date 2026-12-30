module

public import HarmonicMap.SixSphere.SelfDEThreeAOne
public import HarmonicMap.SixSphere.SelfDECurve
public import HarmonicMap.SixSphere.SelfDEParity
import HarmonicMap.SixSphere.AngularFrame

/-!
# The degree inequality (DE)

III.3A.1, `main.tex` lines 11807–11887. Bound the scalar curve and
insert the energy expansion. The even part retains the actual pairing,
the off-diagonal moment and both absolutely convergent tails.
-/

open Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

variable {u : 𝔼 → 𝔼}

/-- The sharper bound just before adding the spectral expansion for the energy. -/
theorem self_de_budget (hu : IsStableLink 6 6 u)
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
    (9.386 + 32.5 * v + 6.72 * ℓ) * D.B + 1.9 * L +
      (D.t + 1.9 * (0.70 * (D.t * D.rOdd))) ≤
        0.3393 * D.s + 0.8873 * D.s * v - 0.3838 * l := by
  intro D ℓ v l H W L
  have hs₀ : 0 < D.s := lt_trans (by norm_num) hs
  have hz : 0 < D.z := div_pos (sub_pos.mpr ht) hs₀
  have hℓ : 0 ≤ ℓ := (frame_facts hF hs₀).1 _
  have hB : 0 ≤ D.B := sq_nonneg _
  have h := self_de_three_a_one hu hF hs ht ht' hZ hd hz' hze hX h₆ hl hv hv' hw hT
  have hc := self_de_curve hz.le hz'.le
  have ht₁ : D.t = D.s * D.z := (mul_div_cancel₀ D.t hs₀.ne').symm
  have hv₀ : 0 ≤ v := hv
  change (4.94 + 17.11 * v + 3.54 * ℓ) * D.B + L + 0.70 * (D.t * D.rOdd) ≤
      D.s * (0.096084 + D.z * (2.67335 + 0.0141 * D.z - 2.72 / (1 - 0.2407 * D.z))) +
        0.467 * D.s * v - 0.202 * l at h
  dsimp only at hc
  linarith only [h, ht₁, mul_le_mul_of_nonneg_left hc hs₀.le, mul_nonneg hv₀ hB,
    mul_nonneg hℓ hB]

/-- **(DE)** with the two series indexed by the even and odd round degrees. -/
theorem self_de (hu : IsStableLink 6 6 u)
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
    let n := degreeMass u
    (3.38 + 32.5 * v + 6.72 * ℓ) * D.B + 8 * n 2 +
      (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
      1.9 * L + 18 * n 3 +
      (∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * n (2 * i + 5)) ≤
        0.3393 * D.s + 0.8873 * D.s * v - 0.3838 * l := by
  have h := self_de_budget hu hF hs ht ht' hZ hd hz' hze hX h₆ hl hv hv' hw hT
  have he := self_de_parity (x := x) hu.toIsSmoothLink ht
  have hB : 0 ≤ (sixHarmonics u x).B := sq_nonneg _
  dsimp only at h he ⊢
  rw [he] at h
  linarith only [h, hB]

end HarmonicMap
