module

public import HarmonicMap.SixSphere.SelfOddApplied
public import HarmonicMap.SixSphere.SelfEvenElevenApplied
public import HarmonicMap.SixSphere.SelfREElevenCollect
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.WeightedMean

/-!
# The spherical comparison in reflection coordinates

III.3C.5, `main.tex` lines 12815–12891. Both comparisons use one
quadratic splitting of the smooth link. The retained odd norms are
the reflection and kernel bounds before relaxation to angular weights.
The reflection and cubic basis work simultaneously for all parameters.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- (RE11) with the projected odd costs of (RE7) and (RE12). -/
theorem self_re_eleven {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {α : Fin 7 → ℝ} (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hα₀ : ∀ i, 0 ≤ α i) (hα : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.226) (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044) :
    let Y := sixHarmonics u x
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let l := Y.s * ℓ
    let n := degreeMass u
    let m := Real.sqrt v
    let V := fun i => J (2 * i + 3)
    let H := fun A : ℕ → Fin 7 → 𝓛 =>
      (∀ i r, A i r ∈ sphericalHarmonic 6 (2 * i + 3)) ∧
      Summable (fun i => selfOddMass (A i)) ∧
      Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (A i))
    let σ := fun i => if Fin.last 6 = i then (-1 : ℝ) else 1
    ∃ T : 𝓛 →ₗᵢ[ℝ] 𝓛, Function.Involutive T ∧ (∀ φ ∈ sphericalHarmonic 6 0, T φ = φ) ∧
      (∀ i φ, T (sphereMul 6 (e i) φ) = σ i • sphereMul 6 (e i) (T φ)) ∧
      let W := fun i => selfWeakTarget (V i)
      let E := fun i => selfRadialEven T (selfStrongTarget (V i))
      let O := fun i => selfRadialOdd T (selfStrongTarget (V i))
      let φ := V 0 (Fin.last 6)
      let p := (2 : ℝ)⁻¹ • (φ + T φ)
      let q := (2 : ℝ)⁻¹ • (φ - T φ)
      let Z := (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), e (Fin.last 6)⟫ * φ ξ ∂μ) ^ 2
      let Rw := 12 * ‖p‖ ^ 2 + 6 * (1 - m) * ‖q‖ ^ 2 + 6 * m * Z
      H E ∧ H O ∧ H W ∧ (∀ i r, T (E i r) = E i r) ∧ (∀ i r, T (O i r) = -O i r) ∧
      let s := firstHarmonicMass u
      let a := fun i : Fin 6 => Real.sqrt (x i.castSucc)
      let c := Real.sqrt (16 * s / 6237)
      let k := (99 : ℝ) / 128
      let Jₛ := sphericalHarmonic 6 5 ⊓ LinearMap.ker (dirStep 6 4 (e (Fin.last 6))).toLinearMap
      let N := ∑ r, ‖Jₛ.starProjection (E 1 r)‖ ^ 2
      let S := ∑ i, a i
      let t := ∑ i, a i * δ i
      let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - t)
      let η := (∑ i, δ i ^ 3) / (7 * v)
      let d := 15.36 - 12.9 * v
      let Dₛ := 16.70 - 20.1 * m - 37.7 * v
      let Di := fun i => d + 38 / 13 * δ i - 3.44 * δ i ^ 2
      let Rₛ := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
      let ρ := Rₛ / (42 * v)
      let ε := (7 - ℓ) / 6 + η / 2 - ρ
      let Λ := 36 * ((7 - ℓ) / 6) - S ^ 2 - 6 * t ^ 2 / (7 * v)
      ∃ Uₛ : Fin 6 → 𝓛, (∀ i, Uₛ i ∈ sphericalHarmonic 6 3) ∧
        (∀ i, ⇑(Uₛ i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
          (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) ∧
        (∀ i j, ⟪Uₛ i, Uₛ j⟫ = if i = j then 1 else 0) ∧
      let Aₛ := fun i j => ⟪Uₛ j, E 0 i⟫
      let T₃ := fun i j : Fin 6 => Aₛ i.castSucc j - (if i = j then c * k * a i else 0)
      let Cₛ := (2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ)) / Dₛ +
        c ^ 2 * (2 * k * (11.5 * (7 - ℓ) + 31.5 * v) -
          k ^ 2 * (d * (7 - ℓ) + 7 * (38 / 13) * v - 3.44 * (7 * v) * ((7 - ℓ) / 6 + η)))
      let K := Cₛ - 0.02577 * s - 3.112 * s * v + (0.0606 + 1.034 * v) * l
      let M := fun r => ⟪sphereAverage u, f r⟫
      let B := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
      let b₂ := fun r => ⟪B, f r⟫
      let E₂ := selfRadialEven T (J 2)
      let O₂ := selfRadialOdd T (J 2)
      let R₁ := 11.68 * (∑ i, ∑ j, T₃ i j ^ 2) + (∑ i, 2 * c * (k * Di i * a i - b i) * T₃ i i) +
        18.8 * (selfOddMass (E 1) - N) + 30 * N +
        0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (E (i + 2)))
      let R₀ := 13.5 * selfOddMass (O 0) + 51 * selfOddMass (O 1) +
        ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (O (i + 2))
      let Rᵧ := Rw + 0.671 * (34 * selfOddMass (W 1) + ∑' i : ℕ,
        (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (W (i + 2)))
      ∀ a₀ γ : ℝ, 0 < a₀ → 0 ≤ γ → γ ≤ 12.48 →
      let t₀ := a₀ / (1 - m)
      let Ps := selfREPenalty ℓ v (γ * (1 - m)) 13.25 (selfStrongMoment M) (selfStrongMoment b₂)
      let Py := selfREPenalty ℓ v 1.644 8.5 (selfWeakMoment M) (selfWeakMoment b₂)
      a₀ * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * n (2 * i + 4)) +
        8.88 * a₀ * selfOddMass O₂ + γ * a₀ * selfEvenAngularMass e (selfStrongTarget E₂) +
        1.644 * t₀ * selfEvenAngularMass e (selfWeakTarget E₂) +
        a₀ * R₀ + t₀ * R₁ + t₀ * Rᵧ + t₀ * (-K + Ps + Py) - 0.0165 * t₀ * l ≤ 0 := by
  intro Y ℓ v δ J l n m V H σ
  have hs₀ : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have hl₀ : 0 ≤ l := mul_nonneg hs₀.le ((frame_facts hF hs₀).1 _)
  have hm : m < 1 := (Real.sqrt_lt hv (by norm_num : (0 : ℝ) ≤ 1)).mpr (hv'.trans (by norm_num))
  choose R g hR using fun i => (exists_quadraticSplit_evenPart hu.toIsSmoothLink i).2
  refine Exists.elim
    (self_odd_applied hu hF f hA hα₀ hα hs ht ht' hZ hd hz' hze hX h₆ hl hv hv' hw hR) ?_
  intro T hT
  refine ⟨T, hT.1, hT.2.1, hT.2.2.1, ?_⟩
  intro W E O φ p q Z Rw
  have hr := hT.2.2.2.2
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, ?_⟩
  intro s a c k Jₛ N S t b η d Dₛ Di Rₛ ρ ε Λ
  refine Exists.elim hr.2.2.2.2.2 ?_
  intro Uₛ hU
  refine ⟨Uₛ, hU.1, hU.2.1, hU.2.2.1, ?_⟩
  intro Aₛ T₃ Cₛ K M B b₂ E₂ O₂ R₁ R₀ Rᵧ a₀ γ ha hγ hγ' t₀ Ps Py
  have he := self_even_eleven_applied hu hF f hs₀ ht hd hz' hv hl hv' hw hR hγ hγ'
    hT.1 hT.2.1 hT.2.2.1
  exact self_re_eleven_collect hv hl₀ hm ha he hU.2.2.2

end HarmonicMap
