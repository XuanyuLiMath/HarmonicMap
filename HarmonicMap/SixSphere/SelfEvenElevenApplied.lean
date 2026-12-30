module

public import HarmonicMap.SixSphere.SelfEvenTenApplied
public import HarmonicMap.SixSphere.SelfEvenElevenPair

/-!
# The even part of the spherical inequality

III.3C.5, `main.tex` lines 12815–12891. Keep the full signed
even block of the comparison on the right, in the form in which
it occurs in the odd estimates.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem even_eleven_collect {T O X Y Z B A D L M C : ℝ}
    (h : T + (O + X) ≤ A + D + L - M - 2 * C) (hp : Y + Z ≤ B + X) :
    (T + O + Y) + Z ≤ B + A + D + L - M - 2 * C := by
  linarith only [h, hp]

/-- Both penalties and all three retained even costs, before scaling by t. -/
theorem self_even_eleven_applied {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hl : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    {R : Fin 7 → 𝔼 →L[ℝ] 𝔼} {g : Fin 7 → 𝔼 → ℝ}
    (hR : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (R α) (g α))
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 12.48)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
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
    let H := selfDEHeight Y.z Y.w (spread x)
    let U := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪R α (e i), e j⟫ ^ 2
    let n := degreeMass u
    let m := Real.sqrt v
    let E := selfRadialEven T (V 2)
    let O := selfRadialOdd T (V 2)
    let a := fun r => ⟪sphereAverage u, f r⟫
    let B := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let b := fun r => ⟪B, f r⟫
    let τ := γ * (1 - m)
    let Rₑ := (1 - m) * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * n (2 * i + 4)) +
      8.88 * (1 - m) * selfOddMass O +
      (τ * selfEvenAngularMass e (selfStrongTarget E) +
        1.644 * selfEvenAngularMass e (selfWeakTarget E))
    Rₑ + (selfREPenalty ℓ v τ 13.25 (selfStrongMoment a) (selfStrongMoment b) +
        selfREPenalty ℓ v 1.644 8.5 (selfWeakMoment a) (selfWeakMoment b)) ≤
      (3.38 + 32.5 * v + 6.72 * ℓ) * Y.B + 8 * n 2 +
        (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
        1.9 * selfDECost H Y.θ U (weightedPair u 2) n
        - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i)) := by
  intro Y ℓ v δ Ξ M V h D C H U n m E O a B b τ Rₑ
  exact even_eleven_collect
    (self_even_ten_applied hu hF f hs ht hd hz' hv hl hv' hw hR hT h₀ hm)
    (self_even_eleven_pair u x e f b E hv hv' hγ hγ')

end HarmonicMap
