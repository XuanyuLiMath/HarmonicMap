module

public import HarmonicMap.SixSphere.SelfOddMatched
public import HarmonicMap.SixSphere.SelfRETwo
import HarmonicMap.SixSphere.AngularFrame

/-!
# Comparison after the even angular estimate

III.3B.2, `main.tex` lines 12142–12259. In the matched frame,
replace the strong reflection-odd contribution by (RE4).
Retain the weak and strong reflection-even costs separately.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem odd_three_b_replace {A B R V E O W L : ℝ}
    (h : A + B ≤ R) (hb : B = V) (hv : V = E + O + W) (hl : L ≤ O) :
    A + (E + L + W) ≤ R := by linarith only [h, hb, hv, hl]

/-- The original comparison with (RE4) on the strong even-angular block. -/
theorem self_odd_three_b {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {α : Fin 7 → ℝ} (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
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
    {R : Fin 7 → 𝔼 →L[ℝ] 𝔼} {g : Fin 7 → 𝔼 → ℝ}
    (hR : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (R α) (g α)) :
    let Y := sixHarmonics u x
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    let M := fun j => ∫ ξ, Ξ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ
    let J := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let D := Matrix.diagonal (selfREWeight δ)
    let C := fun j => ∑ r, ⟪selfREField e D (selfREArray δ) (h j) (J j) r, J (j + 2) r⟫
    let P := fun r => (sphericalHarmonic 6 3).starProjection
      (selfREField e D (selfREArray δ) 16 (J 1) r)
    let l := Y.s * ℓ
    let H₀ := selfDEHeight Y.z Y.w (spread x)
    let U := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪R α (e i), e j⟫ ^ 2
    let L := selfDECost H₀ Y.θ U (weightedPair u 2) (degreeMass u)
    let n := degreeMass u
    let A := (3.38 + 32.5 * v + 6.72 * ℓ) * Y.B + 8 * n 2 +
      (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) + 1.9 * L
    let m := Real.sqrt v
    let V := fun i => J (2 * i + 3)
    let H := fun A : ℕ → Fin 7 → 𝓛 =>
      (∀ i r, A i r ∈ sphericalHarmonic 6 (2 * i + 3)) ∧
      Summable (fun i => selfOddMass (A i)) ∧
      Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (A i))
    let σ := fun i => if Fin.last 6 = i then (-1 : ℝ) else 1
    ∃ T : 𝓛 →ₗᵢ[ℝ] 𝓛, Function.Involutive T ∧ (∀ φ ∈ sphericalHarmonic 6 0, T φ = φ) ∧
      (∀ i φ, T (sphereMul 6 (e i) φ) = σ i • sphereMul 6 (e i) (T φ)) ∧
      (∀ i, T (P i) = σ i • P i) ∧
      let W := fun i => selfWeakTarget (V i)
      let E := fun i => selfRadialEven T (selfStrongTarget (V i))
      let O := fun i => selfRadialOdd T (selfStrongTarget (V i))
      H E ∧ H O ∧ H W ∧ (∀ i r, T (E i r) = E i r) ∧ (∀ i r, T (O i r) = -O i r) ∧
      (A - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i))) +
        (selfOddCost e δ P E +
          (1 - m) * (13.5 * selfOddMass (O 0) + 51 * selfOddMass (O 1) +
            ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) *
              selfOddMass (O (i + 2))) +
          selfOddCost e δ P W) ≤
        -0.02577 * Y.s - 3.112 * Y.s * v + (23 / 63 - 0.3838) * l := by
  intro Y ℓ v δ Ξ M J h D C P l H₀ U L n A m V H σ
  have h7 := (frame_facts hF (lt_trans (by norm_num) hs)).2.1
  have he := self_re_two hu hF f hs ht ht' hZ hd hz' hze hX h₆ hl hv hv' hw hR
  have hc := self_odd_compare hu.toIsSmoothLink e f (self_re_spread h7 hl hv').1
  obtain ⟨T, hT, h₀, hm, hp, hE, hO, hW, htE, htO, hb, hlb⟩ :=
    self_odd_matched hu.toIsSmoothLink hA h7 hl hv hv'
  exact ⟨T, hT, h₀, hm, hp, hE, hO, hW, htE, htO, odd_three_b_replace he hc hb hlb⟩

end HarmonicMap
