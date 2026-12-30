module

public import HarmonicMap.Defs.SelfWSStrong
public import HarmonicMap.Defs.SixSphereHarmonics

/-!
# The full strong comparison

III.4G.4 of `main.tex`. These quantities use the singular frame and
signed height measure of the smooth-link comparison.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The coefficient a of the spherical comparison in (4F.1). -/
noncomputable def selfWSScale (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (d₀ : Fin 7 → ℝ) : ℝ :=
  let M₀ := 75 * Real.pi / 256
  let ρ₀ := (∑ i : Fin 6, d₀ i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - ρ₀)
  let p := 52 * ‖S₀‖ / 6.85
  let α := d₀ (Fin.last 6)
  let n := e (Fin.last 6)
  let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
  let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
  let m := π₀ (sphereAverage u)
  let b := π₀ B₀
  let v := m + (0.2 : ℝ) • b
  let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let R := selfWRSixR β Y
  let L := 10 * α ^ 2
  let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
  A

/-- Items 1–3 and 5 of the Chapter 4 summary. -/
noncomputable def selfWSBase (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (d₀ : Fin 7 → ℝ) : ℝ :=
  let n := e (Fin.last 6)
  let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  let m := π₀ (sphereAverage u)
  let b := π₀ B₀
  let v := m + (0.2 : ℝ) • b
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let H₀ := 396203 / 5600 - 9226893 / 409600 * Real.pi
  (-H₀) + selfWSTrial u e f - 9.14 * ‖j‖ ^ 2 + (selfStrongTerms u e f).1 +
    selfWSAdjacent u e f + selfWSSpread u e f d₀ - selfWSTrace u e f d₀ +
    selfWSRetained u e f d₀

/-- Item 4, retaining the shifted strong cubic, both mean forms and the scalar correction. -/
noncomputable def selfWSPenalty (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (x : Fin 7 → ℝ)
    (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (Uₛ : Fin 6 → 𝓛) (a₀ γ : ℝ) : ℝ :=
  let Y := sixHarmonics u x
  let ℓ := x (Fin.last 6)
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  let J := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
  let l := Y.s * ℓ
  let m := Real.sqrt v
  let V := fun i => J (2 * i + 3)
  let E := fun i => selfRadialEven T (selfStrongTarget (V i))
  let O := fun i => selfRadialOdd T (selfStrongTarget (V i))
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
  let t₀ := a₀ / (1 - m)
  let Ps := selfREPenalty ℓ v (γ * (1 - m)) 13.25 (selfStrongMoment M) (selfStrongMoment b₂)
  let Py := selfREPenalty ℓ v 1.644 8.5 (selfWeakMoment M) (selfWeakMoment b₂)
  a₀ * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) *
    selfOddMass (selfStrongTarget (J (2 * i + 4)))) +
    8.88 * a₀ * selfOddMass (selfStrongTarget O₂) +
    γ * a₀ * selfEvenAngularMass e (selfStrongTarget E₂) +
    a₀ * R₀ + t₀ * R₁ + t₀ * (-K + Ps + Py) - 0.0165 * t₀ * l

end HarmonicMap
