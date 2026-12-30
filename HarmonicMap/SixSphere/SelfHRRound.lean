module

public import HarmonicMap.SixSphere.SelfHREven
public import HarmonicMap.SixSphere.SelfHBOddRound
public import HarmonicMap.SixSphere.SelfHROdd
public import HarmonicMap.SixSphere.SelfHRCollect
public import HarmonicMap.SixSphere.SelfHRPack

/-!
# Joint spherical estimate for the smooth displacement

III.5B–D and III.6A.1 of `main.tex`. Spend the strong spherical terms of
(RE11) and the part of (RE12) from round degree five onward. The matrix
term at round degree three and the signed scalar terms are still separate.
-/

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- All high angular energies and the low charges in the same strong frame. -/
theorem self_hr_round {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {g b a₀ δ : ℝ} (hg : 0 ≤ g) (ha : g ≤ a₀) (hb : 0 ≤ b) (hb' : b ≤ a₀)
    (hd : 0 ≤ δ) (hd' : δ ≤ 12.48)
    {t₀ σ₀ : ℝ} (ht : 0 ≤ t₀) (hs : σ₀ ≤ a₀) (hs' : σ₀ ≤ 0.60 * t₀) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun c i t l => harmonicProj 5 i (fun η : 𝕋 => F c t η l)
    let X := fun c i t l => harmonicProj 5 i (fun η : 𝕋 => D c t η l)
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun (odd : Bool) k => if odd then (fun ξ => (y k ξ - y k (-ξ)) / 2)
      else (fun ξ => (y k ξ + y k (-ξ)) / 2)
    let V := fun o k i t => harmonicProj 5 i (fun η : 𝕋 => H o k (Z t η))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let Λ := fun c i t => ((∑ k, ‖X c i t k‖ ^ 2) +
      sphericalEigenvalue 5 i * (∑ k, ‖x c i t k‖ ^ 2)) / s t
    let R := fun c i => ∫ t, Λ c i t ∂ν
    let P := fun j i => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let U := selfOddMass (selfStrongTarget (selfRadialOdd T (P 2)))
    let V₂ := selfEvenAngularMass e (selfStrongTarget (selfRadialEven T (P 2)))
    let L := fun j => sphericalEigenvalue 6 (2 * j + 4) *
      selfOddMass (selfStrongTarget (P (2 * j + 4)))
    let I := fun t => b * ((12 / s t - 1.52 - δ) * (∑ k, ‖x 1 2 t k‖ ^ 2) +
      (∑ k, ‖X 1 2 t k‖ ^ 2) / s t)
    let H₂ := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let D₂ := fun t => WithLp.toLp 2 (fun i => (H₂ t i - H₂ (-t) i) / 2)
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let b₂ := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let g₂ := fun t => D₂ t - (21 / 4 * t * s t) • b₂
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let E₁ := fun t => (1 / 2 : ℝ) • (D₀ t + D₀ (-t))
    let M := fun t => ‖O t‖ ^ 2 / 6
    let R₁ := fun t => (‖E₁ t‖ ^ 2 / 6 + 5 * M t) / s t
    let M₃ := fun t => ∑ k, ‖x (-1) 3 t k‖ ^ 2
    let Y := fun t (k : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f k.castSucc⟫ : ℝ) ∂σ
    let W₀ := fun t => WithLp.toLp 2 (fun k => (Y t k - Y (-t) k) / 2)
    let M₂ := fun t => ∑ k, ‖x (-1) 2 t k‖ ^ 2
    let J₂ := fun t => ((∑ k, ‖X (-1) 2 t k‖ ^ 2) + (12 - 24 * s t) * M₂ t) / s t
    let Oₛ := fun i => selfRadialOdd T (selfStrongTarget (P (2 * i + 3)))
    let o := fun j => WithLp.toLp 2 (fun k => selfZonalCoeff ν (fun t => W₀ t k) j)
    let F₀ := fun i => selfFOWeight (2 * i + 3) * ‖o (2 * i + 3)‖ ^ 2
    let G := fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) *
      selfOddMass (Oₛ (i + 2))
    let Eₛ := fun i => selfRadialEven T (selfStrongTarget (P (2 * i + 3)))
    let Jₛ := sphericalHarmonic 6 5 ⊓ LinearMap.ker (dirStep 6 4 a).toLinearMap
    let N := ∑ i, ‖Jₛ.starProjection (Eₛ 1 i)‖ ^ 2
    let B₇ := fun i => sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (Eₛ (i + 2))
    Integrable I ν ∧ Integrable R₁ ν ∧ Integrable M₂ ν ∧ Integrable J₂ ν ∧
      Summable L ∧ Summable G ∧ Summable F₀ ∧ Summable B₇ ∧
      (∀ c, c = 1 ∨ c = -1 →
        (∀ i, Integrable (Λ c (i + 4)) ν ∧ (∀ᵐ z ∂ν, 0 ≤ Λ c (i + 4) z)) ∧
        Summable (fun i => R c (i + 4))) ∧
      ∃ p : Fin 6 → ℕ → 𝓛,
        let m := fun j => ∑ k, ‖p k j‖ ^ 2
        let m₇ := fun i => sphericalEigenvalue 6 (2 * i + 7) * m (2 * i + 7)
        (∀ k j, Odd j → ∃ Q : ℝ → 𝓗, selfCylProfile e (P j k.castSucc) Q ∧
          selfCylProfile e (p k j) (fun z => (sphericalHarmonic 5 1).starProjection (Q z))) ∧
        (∀ k j, p k j ∈ sphericalHarmonic 6 j) ∧ (∀ k j, p k (2 * j) = 0) ∧
        (∀ k, HasSum (fun j => ‖p k j‖ ^ 2) (∫ t, ‖V true k 1 t‖ ^ 2 ∂ν)) ∧ Summable m₇ ∧
        a₀ * (∫ t, ‖g₂ t‖ ^ 2 / s t ∂ν) +
          (g * ((∫ t, R₁ t ∂ν) - 5.12 * (∫ t, M t ∂ν)) + 8.88 * (a₀ - g) * (∫ t, M t ∂ν)) +
          (∫ t, I t ∂ν) +
          ((13.5 * g * (∫ t, M₂ t ∂ν) + 1.44 * g * (∫ t, J₂ t ∂ν)) + a₀ * (∑' i, F₀ i)) +
          36 * a₀ * (∫ t, M₃ t ∂ν) + t₀ * (18.8 * m 5 + 0.60 * (∑' i, m₇ i)) +
          σ₀ * ((∑' i, R 1 (i + 4)) + ∑' i, R (-1) (i + 4)) ≤
          a₀ * (∑' j, L j) + 8.88 * a₀ * U + (12.48 - δ) * a₀ * V₂ +
          a₀ * (13.5 * selfOddMass (Oₛ 0) + 51 * selfOddMass (Oₛ 1) + ∑' i, G i) +
          t₀ * (18.8 * (selfOddMass (Eₛ 1) - N) + 30 * N + 0.60 * (∑' i, B₇ i)) := by
  intro B a r Z q d F D x X y H V ν s Λ R P U V₂ L I H₂ D₂ J b₂ g₂ A₀ D₀ O E₁ M R₁ M₃
    Y W₀ M₂ J₂ Oₛ o F₀ G Eₛ Jₛ N B₇
  obtain ⟨iI, iR, ia, sl, se, he⟩ := self_hr_even hu e f hT h₀ hM hg ha hb hb' hd hd'
  obtain ⟨iM, iJ, sg, sf, ib, so, ho⟩ := self_hb_odd_round hu e f hT h₀ hM hg ha
  obtain ⟨-, sb, sh, p, hp⟩ := self_hr_odd hu e f hT h₀ hM
  let W := fun o k i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt (H o k)) (Z t η) a)
  let A := fun o k i t =>
    (‖W o k i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V o k i t‖ ^ 2) / s t
  have hi (o k i) : Integrable (A o k i) ν := by
    cases o
    · exact ia k i
    · exact ib k i
  obtain ⟨hL, hh⟩ := self_hr_collect hu e f hs hs' hi se so sh
  refine ⟨iI, iR, iM, iJ, sl, sg, sf, sb, hL, p, ?_⟩
  intro m m₇
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    self_hr_pack ht he ho hp.2.2.2.2.2 hh⟩

end HarmonicMap
