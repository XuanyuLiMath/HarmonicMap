module

public import HarmonicMap.SixSphere.SelfWZFirst
public import HarmonicMap.SixSphere.SelfWZFrame
public import HarmonicMap.SixSphere.SelfWZAllocation
public import HarmonicMap.SixSphere.SelfWZDiagonalLink
import Mathlib.Tactic.Linarith

/-!
# Using the weak spherical reserve

III.4G.4 of `main.tex`. Choose the frame and both projections in the
first-mode estimate. Its mean and parity costs cancel against (RE11).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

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

private theorem wz_match {N G Z R X Y M T U H D F A B E L P W K : ℝ}
    (h₁ : N + G + Z ≤ R + X + Y + M + T + U + H + D + F + A + B)
    (h₂ : F + X + Y + E + L ≤ P + W) (h₃ : R - N = K) :
    G + Z + E + L ≤ K + M + T + U + H + D + A + B + P + W := by
  linarith only [h₁, h₂, h₃]

/-- First diagonal, two signed sources, and the full weak cost from (RE11). -/
theorem self_wz_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {d₀ : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = d₀ i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = d₀ i • e i)
    {S : 𝓛 →ₗᵢ[ℝ] 𝓛} (hS : Function.Involutive S)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, S φ = φ)
    (hM : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ))
    (p δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hl : d₀ (Fin.last 6) ^ 2 ≤ 0.1) (hp : p ^ 2 ≤ 1) :
    let α := d₀ (Fin.last 6)
    let n := e (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
    let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let m := π₀ (sphereAverage u)
    let b := π₀ B₀
    let v := m + (0.2 : ℝ) • b
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let d := fun z : ℝ => 37.5 * h + (18.5 / 7 - 38.5 * z ^ 2) * K - (3.5 + 7 * Λ) * α * z
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let y := fun z η => (⟪u₀ z η, f (Fin.last 6)⟫ : ℝ)
    let V := fun z => harmonicProj 5 1 (fun η : 𝕋 => y z η)
    let E := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun z => harmonicProj 5 1 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let y₀ := fun z => ∫ η : 𝕋, y z η ∂σ
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let s := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let L := 10 * α ^ 2
    let W := 15.375 - 10 / (1 + 5.5 * P)
    let A := g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)
    let t := A / (1 - δ)
    let hB := min (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt (α ^ 2) + 0.369 * Real.sqrt R) ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * L)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let Z := fun i z => ∑ k : Fin 6, degreeStep 5 1 k (B i k z)
    let C := fun i (z : ℝ) => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let Q := fun z : ℝ => X v + (2.625 * z ^ 2 - 0.575) • X b
    let f₀ := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (Z 0 z + Z 0 (-z)) - Q z)
    let g₀ := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (Z 0 z - Z 0 (-z)))
    let U₀ := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 2 z + Z 2 (-z)) + Q z)
    let T₀ := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 2 z - Z 2 (-z)))
    let H := fun z => (10 * (1 - z ^ 2) + 2) * ‖f₀ z‖ ^ 2 + (6 * (1 - z ^ 2) + 1) * ‖g₀ z‖ ^ 2 +
      12 * ‖U₀ z‖ ^ 2 + 15 * ‖T₀ z‖ ^ 2
    let G₁ := fun z => selfWDHO (z ^ 2) s * ‖E z‖ ^ 2 + selfWDHE (z ^ 2) * ‖O z‖ ^ 2
    let M := fun z => 2 * r z * (C 0 z * ⟪Z 0 z, V z⟫ + C 6 z * ⟪Z 2 z, V z⟫)
    let T := fun z => y₀ z * ⟪V z, X (J z)⟫ +
      (62.5 * (α * z - w z) * ⟪V z, X j⟫ + 2 * r z * d z * ⟪X j, V z⟫)
    let U := fun z => 62.5 * (α * z - w z) * ⟪V z, ∑ i, (j i : ℝ) • B 1 i z⟫
    let D := fun z => ∑ i : Fin 6, ‖B 1 i z‖ ^ 2
    let e₀ := fun z => (y₀ z - y₀ (-z)) / 2 - α * z
    let V₁ := fun z => harmonicProj 5 1 (fun η : 𝕋 =>
      (⟪conformalField u n (G (r z • (η : 𝔽)) + z • n), f (Fin.last 6)⟫ : ℝ))
    let s₀ := fun z : ℝ => 1 - z ^ 2
    let Bc := fun z => selfWRBc + 1.14 * s₀ z
    let Ac := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let Wc := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let Cc := fun z : ℝ => selfWRFourC β Y (z ^ 2)
    let k := fun z => 2 * α * z * Cc z
    let T₁ := fun z => (Bc z + selfWRSigma / s₀ z) * ‖V₁ z‖ ^ 2 +
      (selfWRPotential z + 5 * (Ac z + selfWRSigma / s₀ z) - Wc z - 2.625 - 2.15) * ‖V z‖ ^ 2 +
      k z * ⟪E z, O z⟫
    let E₂ := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O₂ := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let E₃ := fun z => harmonicProj 5 3 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O₃ := fun z => harmonicProj 5 3 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let G₂ := fun z => (12 / r z ^ 2 - 11.26) * ‖E₂ z‖ ^ 2
    let G₃ := fun z => (8 / r z ^ 2 - 2) * ‖O₂ z‖ ^ 2
    let V₄ := fun z => ∑' i : ℕ, ‖harmonicProj 5 (i + 4) (fun η : 𝕋 => y z η)‖ ^ 2
    let H₄ := s * ((∫ z, G₂ z ∂ν) + ∫ z, G₃ z ∂ν) + 36 * s * (∫ z, ‖E₃ z‖ ^ 2 ∂ν) +
      14 * s * (∫ z, ‖O₃ z‖ ^ 2 ∂ν) + 34 * s * (∫ z, V₄ z ∂ν)
    let P₀ := fun i => harmonicProj 6 i (fun ξ : 𝕊 => ⟪u ξ, f (Fin.last 6)⟫)
    let J₂ := fun r => harmonicProj 6 2 (fun ξ => ⟪u ξ, f r⟫)
    let Q₀ := selfEvenAngularMass e (selfWeakTarget (selfRadialEven S J₂))
    let U₂ := ‖selfRadialOdd S J₂ (Fin.last 6)‖ ^ 2
    let W₃ := fun i => selfWeakTarget (fun r => harmonicProj 6 (2 * i + 3) (fun ξ => ⟪u ξ, f r⟫))
    let N₃ := fun i => selfOddMass (W₃ i)
    let d₃ := fun i : ℕ => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let K₃ := 34 * N₃ 1 + ∑' i, d₃ i * N₃ (i + 2)
    let φ := harmonicProj 6 3 (fun ξ => ⟪u ξ, f (Fin.last 6)⟫)
    let p₃ := (2 : ℝ)⁻¹ • (φ + S φ)
    let q := (2 : ℝ)⁻¹ • (φ - S φ)
    let Z₀ := (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), n⟫ * φ ξ ∂μ) ^ 2
    let Rw := 12 * ‖p₃‖ ^ 2 + 6 * (1 - δ) * ‖q‖ ^ 2 + 6 * δ * Z₀
    let R₀ := A * (∑' i, sphericalEigenvalue 6 (2 * i + 4) * ‖P₀ (2 * i + 4)‖ ^ 2) +
      8.88 * A * U₂ + 1.644 * t * Q₀ + t * (Rw + 0.671 * K₃)
    (0.15 * ‖B₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α ^ 2 →
    Integrable G₁ ν ∧ Integrable G₂ ν ∧ Integrable G₃ ν ∧ Integrable M ν ∧
    Integrable T ν ∧ Integrable U ν ∧ Integrable H ν ∧ Integrable D ν ∧
    (∫ z, G₁ z ∂ν) + (∫ z, 8.62 * p * r z * ‖V z‖ ^ 2 ∂ν) +
      6 * (t - s) * (∫ z, e₀ z ^ 2 ∂ν) + H₄ ≤
    (∫ z, T₁ z ∂ν) + (∫ z, M z ∂ν) + (∫ z, T z ∂ν) + (∫ z, U z ∂ν) +
      (∫ z, H z ∂ν) + hB * (∫ z, D z ∂ν) +
      (α ^ 2 * (1.7 * ‖b‖ + 56.5 * ‖v‖) ^ 2 / 24 + 0.20 * α ^ 2) +
      s / (1 + 0.53 * s) * (Real.sqrt 0.8 * |β| + Real.sqrt 0.83 * |Y / 10|) ^ 2 +
      R₀ + W * (∫ z, e₀ z ^ 2 ∂ν) := by
  intro α n B₀ π₀ β Y m b v G ν r h K Λ w d j J X u₀ y V E O y₀ g s P R L W A t hB p₀ B Z C Q
    f₀ g₀ U₀ T₀ H G₁ M T U D e₀ V₁ s₀ Bc Ac Wc Cc k T₁ E₂ O₂ E₃ O₃ G₂ G₃ V₄ H₄ P₀ J₂ Q₀ U₂ W₃
    N₃ d₃ K₃ φ p₃ q Z₀ Rw R₀ hb
  obtain ⟨hP, hA₀, ht, hs, hsA, hst⟩ := self_wz_frame f B₀ (sphereAverage u) α p δ hδ hδ' hb
  obtain ⟨-, i₂, i₃, ⟨φ₂, hφ₂, hq⟩, c, -, ⟨φ₃, hφ₃, hc⟩, -, ha⟩ :=
    self_wz_allocation hu hA hA' hS h₀ hM W hA₀ (hA₀.trans ht) hδ hs hsA hst
  obtain ⟨-, i₁, -, iM, iT, iU, iH, iD, -, hf⟩ :=
    self_wz_first hu hA' hS h₀ hM b m β Y p t hl hp hP ht hφ₂ hq hφ₃ hc
  exact ⟨i₁, i₂, i₃, iM, iT, iU, iH, iD, wz_match hf ha (self_wz_diagonal_link hu e f β Y α)⟩

end HarmonicMap
