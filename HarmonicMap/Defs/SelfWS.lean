module

public import HarmonicMap.Defs.SelfComparison
public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.Defs.SelfSphere
public import HarmonicMap.Defs.SelfZonal
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Strong angular costs and the weak spherical penalty

III.4G.4 of `main.tex`. These quantities use the singular frame and
signed height measure of the smooth-link comparison.
-/

open MeasureTheory Metric Set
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

/-- The weak-target part of the spherical penalty (RE11). -/
noncomputable def selfWSSphere (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (S : 𝓛 →ₗᵢ[ℝ] 𝓛)
    (A t δ : ℝ) : ℝ :=
  let n := e (Fin.last 6)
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
  R₀

/-- Strong cost for weak degrees at least three and the equal-degree pairing at two. -/
noncomputable def selfWSHigh (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) : ℝ :=
  let n := e (Fin.last 6)
  let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
  let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
  let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
  let Zh := fun n j z => ∑ k, degreeStep 5 (n + 1) k (B j k z)
  let Ah := fun n z => (selfModeU n)⁻¹ • Zh n n z
  let Mh := fun n z => ∑ i : Fin 6, ‖B n i z‖ ^ 2
  let Sh := fun z => 4.42 * r z * ‖Ah 2 z‖ ^ 2 + 5.6 * ‖Ah 3 z‖ ^ 2 +
    2 * Mh 2 z + 2 * Mh 3 z + 15.3 * (∑' i, Mh (i + 4) z)
  ∫ z, Sh z ∂ν

/-- Strong part of (AW2), with the cubic normalized as a lowering component. -/
noncomputable def selfWSTwo (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (d₀ : Fin 7 → ℝ) : ℝ :=
  let M₀ := 75 * Real.pi / 256
  let ρ₀ := (∑ i : Fin 6, d₀ i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - ρ₀)
  let n := e (Fin.last 6)
  let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
  let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
  let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
  let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫
  let Zh := fun n j z => ∑ k, degreeStep 5 (n + 1) k (B j k z)
  let κ := 54 * ‖S₀‖
  let θ₀ := NormedSpace.normalize (harmonicProj 5 2 θ)
  let L₂ := fun z => (2 : ℝ) • Zh 1 1 z
  let L₃ := fun z => (Real.sqrt 3 / 2)⁻¹ • Zh 1 3 z
  let S₂ := fun z : ℝ =>
    let Sv := (1 / 2 : ℝ) • (L₂ z - L₂ (-z))
    let R₁ := (1 / 2 : ℝ) • (L₂ z + L₂ (-z)) - (κ / 54) • θ₀
    let Qv := (1 / 2 : ℝ) • (L₃ z + L₃ (-z))
    let Tv := (1 / 2 : ℝ) • (L₃ z - L₃ (-z))
    1.30 * r z * ‖Sv‖ ^ 2 + 5 * ‖R₁‖ ^ 2 + 11 * (‖Qv‖ ^ 2 + ‖Tv‖ ^ 2)
  ∫ z, S₂ z ∂ν

/-- The four strong charges in (WH9). -/
noncomputable def selfWSOne (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) : ℝ :=
  let n := e (Fin.last 6)
  let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), n⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  let m := π₀ (sphereAverage u)
  let b := π₀ B₀
  let v := m + (0.2 : ℝ) • b
  let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
  let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
  let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
  let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
  let Z := fun i z => ∑ k : Fin 6, degreeStep 5 1 k (B i k z)
  let Q := fun z : ℝ => X v + (2.625 * z ^ 2 - 0.575) • X b
  let f₀ := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (Z 0 z + Z 0 (-z)) - Q z)
  let g₀ := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (Z 0 z - Z 0 (-z)))
  let U₀ := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 2 z + Z 2 (-z)) + Q z)
  let T₀ := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z 2 z - Z 2 (-z)))
  let H := fun z => (10 * (1 - z ^ 2) + 2) * ‖f₀ z‖ ^ 2 + (6 * (1 - z ^ 2) + 1) * ‖g₀ z‖ ^ 2 +
    12 * ‖U₀ z‖ ^ 2 + 15 * ‖T₀ z‖ ^ 2
  ∫ z, H z ∂ν

/-- Total squared mass of the first strong angular projection. -/
noncomputable def selfWSOneMass (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) : ℝ :=
  let n := e (Fin.last 6)
  let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
  let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
  let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
  let D := fun z => ∑ i : Fin 6, ‖B 1 i z‖ ^ 2
  ∫ z, D z ∂ν

end HarmonicMap
