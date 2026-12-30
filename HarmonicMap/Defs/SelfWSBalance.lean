module

public import HarmonicMap.Defs.SelfWS
public import HarmonicMap.Defs.SelfWRDensity
public import HarmonicMap.Defs.SelfWRFour

/-!
# The terms of the strong comparison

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

/-- The retained radial terms, (4G.1), all four costs in item 3, and (4G.2).
The subtraction of the original radial form is on the other side. -/
noncomputable def selfWSRetained (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) : ℝ :=
  let ρ := (∑ i : Fin 6, α i.castSucc) / 6
  let M₀ := 75 * Real.pi / 256
  let S₀ := (Real.sqrt 6 / (7 * M₀)) •
    Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ)
  let p := 52 * ‖S₀‖ / 6.85
  let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
  let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
  let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
  let M := 75 * Real.pi / 256
  let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
  let h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
  let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  let v := ⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * ⟪b, f (Fin.last 6)⟫
  let V := 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2
  let l := α (Fin.last 6) ^ 2
  let μ₀ := ⟪sphereAverage u, f (Fin.last 6)⟫
  let b₀ := ⟪b, f (Fin.last 6)⟫
  let R := (0.15 * b₀ ^ 2 + 6.5 * μ₀ ^ 2) / 0.03857
  let w := P (sphereAverage u) + (0.2 : ℝ) • P b
  let g := 20 * ‖P b‖ ^ 2 + 280 * ‖w‖ ^ 2
  let s₀ := 12 * ‖P b‖ ^ 2 + 160 * ‖w‖ ^ 2
  let α₇ := α (Fin.last 6)
  let d := (37 - 10 * p) * l
  let C := fun z => 20.3558 + 0.684 * (1 - p ^ 2) * r z - d +
    z ^ 2 * (42.7562 / (1 + r z) - 28.20 + 9.8865 * r z)
  let Hₒ := fun z => (F (-z) - F z) / 2
  let W₀ := 10 * v
  let Q₀ := 1 + 7.90 * p ^ 2 + 27 * l
  let Z₀ := 7 * (∫ z, z * Hₒ z ∂ν)
  let V₁ := ∫ z, (7.90 * p ^ 2 - 1.6 * z ^ 2) * Hₒ z ^ 2 ∂ν
  let N₁ := ∫ z, (Hₒ z - Z₀ * z) ^ 2 ∂ν
  let Rₜ := fun z (η : 𝕋) => P (u (X z η)) - F z • (η : 𝔽)
  let G₁ := 14 * R * (∫ z, (1 - z ^ 2) / selfWRSixW (z ^ 2) * h z ^ 2 ∂ν)
  let bs := P b
  let ps := fun z η => P (u (X z η))
  let Fs := fun z => ∫ η, ps z η ∂σ
  let Us := fun z => (2 : ℝ)⁻¹ • (Fs z + Fs (-z))
  let Vs := fun z => (2 : ℝ)⁻¹ • (Fs z - Fs (-z))
  let μy := W₀ / 10 - 0.2 * b₀
  let hy := 0.69 * b₀ - 3.5 * (W₀ / 10)
  let Ky := 0.45 * b₀ + 1.5 * (W₀ / 10)
  let Db := fun z : ℝ => (1 - z ^ 2)⁻¹ - 1.45
  let Uv := hy * μy + Ky * b₀ / 14
  let Ub := (21 / 8 * hy * b₀ + Ky * (μy + b₀)) / 14 - Uv / 5
  let j := (0.74 : ℝ) • bs - (4.25 : ℝ) • w
  let ηs := fun z => Us z - (Db z • bs + w)
  let Δ := ∫ z, (1 - z ^ 2) * ‖ηs z‖ ^ 2 ∂ν
  let Rm := selfWRSixR b₀ W₀
  let fs := fun z => Us z - ((2.625 * z ^ 2 - 0.575) • bs + w)
  let o₃ := ∫ z, selfZonal 3 z • Vs z ∂ν
  let My := b₀ + 95 * μ₀
  let ρm := 1 - 1.63 * α₇ ^ 2
  let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (ρm - Rm))
  let R' := fun z η => Rₜ z η - Fs z
  let S' := fun z => ∫ η, ⟪(1 / 2 : ℝ) • (R' z η + R' (-z) η),
    (1 / 2 : ℝ) • (R' z η - R' (-z) η)⟫ ∂σ
  let hB := min (min (1 + 0.60 * g)
    (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt Rm) ^ 2))
    (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))
  let Xo :=
    62.5 * α₇ ^ 2 / 14 * ⟪(0.6 : ℝ) • bs + (2 : ℝ) • w, j⟫ -
      62.5 * ⟪Ub • bs + Uv • w, j⟫ - α₇ ^ 2 * Rm / (693 * 0.84) * (3.1 * ‖bs‖ + 255 * ‖w‖) ^ 2 -
      6 * Δ - 0.152 * Rm ^ 2 * ‖j‖ ^ 2 - 0.30 * χ * ‖bs‖ ^ 2 -
      (2.2 * χ + 15.25 * α₇ ^ 2 * Rm) * (∫ z, ‖fs z‖ ^ 2 ∂ν) -
      (2.6 * χ + 0.09) * (∫ z, ‖Vs z‖ ^ 2 ∂ν) - 2 * (∫ z, z ^ 2 * ‖Vs z‖ ^ 2 ∂ν) -
      (0.84 + 0.38 * s₀) * ‖o₃‖ ^ 2
  0.005 * b₀ ^ 2 + 17 * v ^ 2 - 40 * ε ^ 2 / M - 1.30 * Q₀ * (ε / M) ^ 2 +
    l * (1.14 - 9.15 * l + 4.39 * ε - V - 0.31 * R) +
    l * (0.15 + 0.57 * l + 16.5 * ‖sphereAverage u‖ ^ 2) +
    ((∫ z, C z * h z ^ 2 ∂ν) - 1.04 * Q₀ * (∫ z, h z ^ 2 ∂ν) - G₁ +
      V₁ - 24.5 * N₁ - (0.26 + 0.65 * l + 0.06) * Z₀ ^ 2) +
    2 * α₇ * (∫ z, z * My * S' z ∂ν) - 0.60 * ‖j‖ ^ 2 +
    Xo - l * (1.7 * ‖bs‖ + 56.5 * ‖w‖) ^ 2 / 24 -
    s₀ / (1 + 0.53 * s₀) * (Real.sqrt 0.8 * |b₀| + Real.sqrt 0.83 * |W₀ / 10|) ^ 2 -
    selfWSHigh u e f - selfWSTwo u e f α - selfWSOne u e f - hB * selfWSOneMass u e f

/-- The radial side of (XY3a) after accounting for angular degree two.
This includes the original strong radial form and the rotation of the weak variance. -/
noncomputable def selfWSMeanCost (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) : ℝ :=
  let ρ := (∑ i : Fin 6, α i.castSucc) / 6
  let M₀ := 75 * Real.pi / 256
  let S₀ := (Real.sqrt 6 / (7 * M₀)) •
    Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ)
  let p := 52 * ‖S₀‖ / 6.85
  let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
  let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
  let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
  let Y := fun t => ∫ η, ⟪u (X t η), f (Fin.last 6)⟫ ∂σ
  let O := fun t => (Y t - Y (-t)) / 2
  let M := 75 * Real.pi / 256
  let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
  let h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
  let H := fun t => ε / M + h t
  let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let v := ⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * ⟪b, f (Fin.last 6)⟫
  let l := α (Fin.last 6) ^ 2
  let G := ∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂μ
  let δJ : ℝ := 9 / 4
  let Λ := 5 - δJ * 0.68 / (1 + 0.10 / 4)
  let c := Λ ^ 2 / (1.1 * δJ)
  let U := ∫ ξ, ⟪u ξ, f (Fin.last 6)⟫ ^ 2 ∂μ
  let Z := ∫ ξ, (⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ^ 2 ∂μ
  let D := l * (c * G + 5 * U + 26.25 * Z)
  let μ₀ := ⟪sphereAverage u, f (Fin.last 6)⟫
  let b₀ := ⟪b, f (Fin.last 6)⟫
  let α₇ := α (Fin.last 6)
  let y := fun z => (Y z + Y (-z)) / 2
  let W := fun z => ∫ η, ⟪conformalField u a (X z η), f (Fin.last 6)⟫ ∂σ
  let T := fun z => 50.2 + 13.5 * (1 - z ^ 2) - r z * (39.6812 - 9.8865 * z ^ 2) -
    3.075 * r z + 0.684 * (1 - p ^ 2) * r z
  let D₀ := (∫ z, selfWRDensity α₇ z (W z) (Y z) ∂ν) + (2 * selfWRSeven / 7 - 1.75) * l
  let D₁ := -D + 2 * α₇ * (∫ z, r z * z * selfWRU (z ^ 2) * H z * O z ∂ν)
  let T₀ := (∫ z, T z * h z ^ 2 ∂ν) + 2 * 9.8865 * (ε / M) * (∫ z, r z * z ^ 2 * h z ∂ν) -
    39.55 * ε ^ 2 / M
  let Hₒ := fun z => (F (-z) - F z) / 2
  let W₀ := 10 * v
  let A₀ := fun z : ℝ => selfWRSixA b₀ W₀ (z ^ 2)
  let B₀ := fun z : ℝ => selfWRFourB b₀ W₀ (z ^ 2)
  let D₂ := fun z : ℝ => selfWRSixD b₀ W₀ (z ^ 2)
  let S₁ := ∫ z, -D₂ z * O z ^ 2 + 2 * α₇ * z * B₀ z * y z * O z +
    2 * r z * Hₒ z * (α₇ * z * selfWRU (z ^ 2) * y z - A₀ z * O z) ∂ν
  let yw := fun t η => (⟪u (X t η), f (Fin.last 6)⟫ : ℝ)
  let N₂ := fun z => (∫ η, yw z η ^ 2 ∂σ) - Y z ^ 2
  let Nₒ := fun z => (N₂ z - N₂ (-z)) / 4
  let h₁ := 0.69 * b₀ - 3.5 * v
  let K := 0.45 * b₀ + 1.5 * v
  let d₁ : ℝ := 1.69
  D₀ + D₁ + T₀ + S₁ -
    75 * d₁ * μ₀ * h₁ + 37 * d₁ / 14 * b₀ * K - 6.25 * h₁ ^ 2 - 27 / 49 * K ^ 2 +
    2 * (∫ z, r z * A₀ z * (1 - H z) * y z ∂ν) - (∫ z, D₂ z * y z ^ 2 ∂ν) +
    2 * α₇ * (∫ z, z * B₀ z * Nₒ z ∂ν)

end HarmonicMap
