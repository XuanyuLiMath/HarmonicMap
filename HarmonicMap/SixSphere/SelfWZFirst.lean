module

public import HarmonicMap.SixSphere.SelfWZRemaining
public import HarmonicMap.SixSphere.SelfWZLink
public import HarmonicMap.SixSphere.SelfWZBalance
public import HarmonicMap.SixSphere.SelfWHLowLink
public import HarmonicMap.SixSphere.SelfWGLink

/-!
# The first angular degree in the weak energy

III.4G.4 of `main.tex`. Use the original angular profiles in all four estimates.
The mean m is unshifted. The two energy witnesses come from (RE11).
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

/-- Remove the low sources and both parity costs at the first angular degree. -/
theorem self_wz_first {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {d₀ : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = d₀ i • e i)
    {S : 𝓛 →ₗᵢ[ℝ] 𝓛} (hS : Function.Involutive S)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, S φ = φ)
    (hM : ∀ i φ, S (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (S φ))
    (b m : 𝔽) (β Y p t : ℝ)
    (hl : d₀ (Fin.last 6) ^ 2 ≤ 0.1) (hp : p ^ 2 ≤ 1)
    {q c : 𝓛} {φ ψ : ℝ → 𝓗} :
    let α := d₀ (Fin.last 6)
    let v := m + (0.2 : ℝ) • b
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let n := e (Fin.last 6)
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
    let N := fun z => selfWRSixD β Y (z ^ 2) * (‖E z‖ ^ 2 + ‖O z‖ ^ 2) -
      2 * (α * z) * selfWRFourC β Y (z ^ 2) * ⟪E z, O z⟫
    let G₁ := fun z => selfWDHO (z ^ 2) s * ‖E z‖ ^ 2 + selfWDHE (z ^ 2) * ‖O z‖ ^ 2
    let M := fun z => 2 * r z * (C 0 z * ⟪Z 0 z, V z⟫ + C 6 z * ⟪Z 2 z, V z⟫)
    let T := fun z => y₀ z * ⟪V z, X (J z)⟫ +
      (62.5 * (α * z - w z) * ⟪V z, X j⟫ + 2 * r z * d z * ⟪X j, V z⟫)
    let U := fun z => 62.5 * (α * z - w z) * ⟪V z, ∑ i, (j i : ℝ) • B 1 i z⟫
    let D := fun z => ∑ i : Fin 6, ‖B 1 i z‖ ^ 2
    let e₀ := fun z => (y₀ z - y₀ (-z)) / 2 - α * z
    let η₀ := fun z => (y₀ z + y₀ (-z)) / 2 - selfWRSixF β Y (z ^ 2)
    let F := fun z => (W + 6 * s) * e₀ z ^ 2 + 36 * s * η₀ z ^ 2
    let u₁ := fun ξ => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
    let V₁ := fun z => harmonicProj 5 1 (fun η : 𝕋 =>
      (⟪conformalField u n (G (r z • (η : 𝔽)) + z • n), f (Fin.last 6)⟫ : ℝ))
    let R₁ := fun z => selfWHOneForm z ‖V₁ z‖ ‖V z‖
    let X₁ := ∫ z, ‖E z‖ ^ 2 ∂ν
    let Y₁ := ∫ z, ‖O z‖ ^ 2 ∂ν
    P + R + 1.63 * α ^ 2 ≤ 1 - 0.429 * p ^ 2 → A ≤ t →
    selfCylProfile e (harmonicProj 6 2 (fun ξ : 𝕊 => u₁ ξ)) φ →
    selfCylProfile e q (fun z => (sphericalHarmonic 5 1).starProjection (φ z)) →
    selfCylProfile e (harmonicProj 6 3 (fun ξ : 𝕊 => u₁ ξ)) ψ →
    selfCylProfile e c (fun z => (sphericalHarmonic 5 1).starProjection (ψ z)) →
    Integrable N ν ∧ Integrable G₁ ν ∧ Integrable R₁ ν ∧ Integrable M ν ∧
    Integrable T ν ∧ Integrable U ν ∧ Integrable H ν ∧ Integrable D ν ∧ Integrable F ν ∧
    (∫ z, N z ∂ν) + (2.625 + 2.15) * (X₁ + Y₁) + (∫ z, G₁ z ∂ν) +
      (∫ z, 8.62 * p * r z * ‖V z‖ ^ 2 ∂ν) ≤
    (∫ z, R₁ z ∂ν) + (8.88 * A * X₁ + 32.35 * s * (X₁ - ‖q‖ ^ 2)) +
      (12 * t * Y₁ + 5.25 * s * (Y₁ - ‖c‖ ^ 2)) +
      (∫ z, M z ∂ν) + (∫ z, T z ∂ν) + (∫ z, U z ∂ν) +
      (∫ z, H z ∂ν) + hB * (∫ z, D z ∂ν) + (∫ z, F z ∂ν) +
      (α ^ 2 * (1.7 * ‖b‖ + 56.5 * ‖v‖) ^ 2 / 24 + 0.20 * α ^ 2) +
      s / (1 + 0.53 * s) * (Real.sqrt 0.8 * |β| + Real.sqrt 0.83 * |Y / 10|) ^ 2 := by
  intro α v G n ν r h K Λ w d j J X u₀ y V E O y₀ g s P R L W A hB p₀ B Z C Q f₀ g₀ U₀ T₀
    H N G₁ M T U D e₀ η₀ F u₁ V₁ R₁ X₁ Y₁ hb ht hφ hq hψ hc
  obtain ⟨iH, iM, iN, _, _, hL⟩ := self_wh_low_link hu e f b v β Y α
  obtain ⟨_, _, _, iU, _, iF, iD, hG⟩ := self_wg_link hu e f m b β Y α p t hl hp hb ht
  obtain ⟨iR, _, _, _, iG, _, hF⟩ :=
    self_wz_remaining hu hA hS h₀ hM b v β Y A t s le_rfl hφ hq hψ hc
  obtain ⟨iT, _, _, _, _, hT⟩ := self_wz_link hu e f b v β Y α
  exact ⟨iN, iG, iR, iM, iT, iU, iH, iD, iF, self_wz_balance hL hG hF hT⟩

end HarmonicMap
