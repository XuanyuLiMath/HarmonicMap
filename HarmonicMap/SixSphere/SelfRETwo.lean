module

public import HarmonicMap.SixSphere.SelfREOne
public import HarmonicMap.SixSphere.SelfREParity
public import HarmonicMap.SixSphere.SelfDE

/-!
# The spherical comparison after rotation

III.3A.2, `main.tex` lines 11922–11958. Add the rotation identity to
(DE). Keep the separate even and odd series and the cubic pairing,
as in the opening of III.3B.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- **(3A.2)** with both parities in the original mass units. -/
theorem self_re_two {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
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
    {T : Fin 7 → 𝔼 →L[ℝ] 𝔼} {g : Fin 7 → 𝔼 → ℝ}
    (hT : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (T α) (g α)) :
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
    let P := fun r => (sphericalHarmonic 6 3).starProjection
      (selfREField e D (selfREArray δ) 16 (V 1) r)
    let l := Y.s * ℓ
    let H := selfDEHeight Y.z Y.w (spread x)
    let W := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪T α (e i), e j⟫ ^ 2
    let L := selfDECost H Y.θ W (weightedPair u 2) (degreeMass u)
    let n := degreeMass u
    let A := (3.38 + 32.5 * v + 6.72 * ℓ) * Y.B + 8 * n 2 +
      (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) + 1.9 * L
    let B := 18 * n 3 +
      ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * n (2 * i + 5)
    (A - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i))) +
      (B - 2 * (∑ r, ⟪P r, V 3 r⟫) - (∑' i : ℕ, M (2 * i + 3)) -
        2 * (∑' i : ℕ, C (2 * i + 3))) ≤
      -0.02577 * Y.s - 3.112 * Y.s * v + (23 / 63 - 0.3838) * l := by
  intro Y ℓ v δ Ξ M V h D C P l H W L n A B
  have hs₀ : 0 < Y.s := lt_trans (by norm_num) hs
  obtain ⟨hm, hc, h₀, h₁, h₂⟩ :=
    self_re_one hu.toIsSmoothLink hu.harmonic hF f hs₀ hl hv'
  refine self_re_parity (A := A) (B := B) hs₀.le hv rfl hm hc h₀ h₁ h₂ ?_
  unfold B
  rw [← add_assoc]
  exact self_de hu hF hs ht ht' hZ hd hz' hze hX h₆ hl hv hv' hw hT

end HarmonicMap
