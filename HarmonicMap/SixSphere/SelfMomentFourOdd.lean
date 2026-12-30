module

public import HarmonicMap.SixSphere.SelfOddWeakApplied
public import HarmonicMap.SixSphere.SelfMomentFourMatched

/-!
# The signed odd estimates with the angular-three square

III.3E.3, `main.tex` lines 13223–13258. The source of the
angular-three displacement is computed for the same cubic basis
as the signed angular-one term.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Stated once for its uses here and in `SelfOddApplied`. -/
theorem self_moment_four_odd_le {A B C X Y Z : ℝ}
    (h : A + (X + Y + Z) ≤ B) (hc : C ≤ X) :
    A + (C + Y + Z) ≤ B := by linarith only [h, hc]

/-- The complete odd block bound before replacing the even costs. -/
theorem self_moment_four_odd {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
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
      let Zₛ := fun i => E 0 i - ∑ j, Aₛ i j • Uₛ j
      ∃ F : Fin 6 → 𝓛,
        (∀ i : Fin 6, P i.castSucc = (c * b i) • Uₛ i + F i) ∧
        (∀ i j, ⟪Uₛ j, F i⟫ = 0) ∧
        (∑ i, ‖F i‖ ^ 2) = 2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ) ∧
      let T₃ := fun i j : Fin 6 => Aₛ i.castSucc j - (if i = j then c * k * a i else 0)
      let Cₛ := (2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ)) / Dₛ +
        c ^ 2 * (2 * k * (11.5 * (7 - ℓ) + 31.5 * v) -
          k ^ 2 * (d * (7 - ℓ) + 7 * (38 / 13) * v - 3.44 * (7 * v) * ((7 - ℓ) / 6 + η)))
      (A - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i))) +
        ((11.68 * (∑ i, ∑ j, T₃ i j ^ 2) + (∑ i, 2 * c * (k * Di i * a i - b i) * T₃ i i) - Cₛ +
            Dₛ * (∑ i : Fin 6, ‖Zₛ i.castSucc - Dₛ⁻¹ • F i‖ ^ 2) +
            18.8 * (selfOddMass (E 1) - N) + 30 * N +
            0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (E (i + 2)))) +
          (1 - m) * (13.5 * selfOddMass (O 0) + 51 * selfOddMass (O 1) +
            ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) *
              selfOddMass (O (i + 2))) +
          (Rw + 0.671 * (34 * selfOddMass (W 1) + ∑' i : ℕ,
            (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (W (i + 2))) -
            l * (0.0957 + v))) ≤
        -0.02577 * Y.s - 3.112 * Y.s * v + (23 / 63 - 0.3838) * l := by
  intro Y ℓ v δ Ξ M J h D C P l H₀ U L n A m V H σ
  refine Exists.elim
    (self_odd_weak_applied hu hF f hA hα hs ht ht' hZ hd hz' hze hX h₆ hl hv hv' hw hR) ?_
  intro T h₁
  refine ⟨T, h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, ?_⟩
  intro W E O φ p q Z Rw
  have hr := h₁.2.2.2.2
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, ?_⟩
  intro s a c k Jₛ N S t b η d Dₛ Di Rₛ ρ ε Λ
  refine Exists.elim (self_moment_four_matched hu.toIsSmoothLink hA hF (lt_trans (by norm_num) hs)
    hα₀ hα h₁.1 h₁.2.1 h₁.2.2.1 hl hv hv') ?_
  intro Uₛ hU
  refine ⟨Uₛ, hU.1, hU.2.1, hU.2.2.1, ?_⟩
  intro Aₛ Zₛ
  refine Exists.elim hU.2.2.2 ?_
  intro F hF₃
  refine ⟨F, hF₃.1, hF₃.2.1, hF₃.2.2.1, ?_⟩
  exact self_moment_four_odd_le hr.2.2.2.2.2 hF₃.2.2.2

end HarmonicMap
