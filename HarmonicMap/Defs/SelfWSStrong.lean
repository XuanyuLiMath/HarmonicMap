module

public import HarmonicMap.Defs.SelfWSBalance

/-!
# The original strong expressions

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

/-- First line of (W7), including the entire projected axial derivative. -/
noncomputable def selfWSTrial (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) : ℝ :=
  let n := e (Fin.last 6)
  let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
  let s := fun z : ℝ => 1 - z ^ 2
  let r := fun z => Real.sqrt (s z)
  let X := fun (z : ℝ) (η : 𝔽) => G (r z • η) + z • n
  let U := fun z η => u (X z η)
  let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
  let p := fun z η => P (U z η)
  let q := fun z η => p z η - η
  let g := fun z η => (⟪η, p z η⟫ : ℝ)
  let v := fun z η => p z η - g z η • η
  let κ := fun z : ℝ => 1 + 0.10 * z ^ 2
  let J := fun z => s z * (5.25 * κ z ^ 2 - 4 * 0.10 * z ^ 2 * κ z + 4 * 0.10 ^ 2 * z ^ 2 * s z)
  let A := fun z : ℝ =>
    5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
  let B := fun z => selfWRBc + 1.14 * s z
  let D₀ := fun z => r z * (39.6812 - 9.8865 * z ^ 2)
  let lam := fun z => 5.1 * κ z ^ 2 - 4.5 * 0.68 * κ z
  let F := conformalField u n
  let S := fun z (η : 𝕋) => B z * ‖P (F (X z η))‖ ^ 2 +
    A z * (gradNormSq (homExt (q z)) η - 5 * ‖q z η‖ ^ 2) +
    lam z * ⟪q z η, currentOperator (q z) η - (5 : ℝ) • q z η⟫ -
    D₀ z * ‖q z η‖ ^ 2 + 5.1 * J z * ‖v z η‖ ^ 2
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
  ∫ z, ∫ η : 𝕋, S z η ∂σ ∂ν

/-- The adjacent term in (2B.2) with the weak square removed. -/
noncomputable def selfWSAdjacent (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) : ℝ :=
  let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let P₀ := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
  let C := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
  let b := P₀ ((14 : ℝ) • (∫ ξ : 𝕊, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
  let m := P₀ (sphereAverage u)
  let v := m + (0.2 : ℝ) • b
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let x := fun t : ℝ => t ^ 2
  let s := fun t => 1 - x t
  let q := fun t => x t - 1 / 7
  let Pq := fun t => m + (21 / 8 * q t) • b
  let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * (s t) ^ 2) •
    (s t • m + (1 - 1.25 * s t) • b)
  let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • Pq t +
    (45 * (-1 + 9.4 * x t - 7.2 * x t ^ 2)) • b
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let F := fun t (w : 𝔽) => B (r t • w) + t • a
  let U := fun t w => u (F t w)
  let p₀ := fun t w => P₀ (U t w)
  let g₀ := fun t w => (⟪w, p₀ t w⟫ : ℝ)
  let G₀ := fun t w => (⟪conformalField u a (F t w), C w⟫ : ℝ)
  let e' := EuclideanSpace.basisFun (Fin 6) ℝ
  let Tr := fun t w => ∑ i, (⟪fderiv ℝ (homExt fun x => p₀ t x - x) w (e' i), e' i⟫ : ℝ)
  let Q := fun t w => p₀ t w - w
  let M := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
  let L := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
  let d := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
  let D := fun t : ℝ => (13 + 6 * t ^ 2) • b + (16 : ℝ) • v
  let P := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
  let J := fun t => E t - (10 : ℝ) • d t + P t - M t • j + L t • j
  let AdjStrong := fun t w => 1 / 2 * ⟪w, J t⟫ * ‖Q t w‖ ^ 2 +
    ⟪Q t w, M t • j + P t - (8 : ℝ) • d t⟫ * (g₀ t w - 1) +
    2 * ⟪Q t w, d t⟫ * Tr t w - 2 * t * ⟪Q t w, D t⟫ * G₀ t w
  ∫ t, ∫ η : 𝕋, AdjStrong t η ∂σ ∂ν

/-- The spread multiplier in (AX5) with the weak square removed. -/
noncomputable def selfWSSpread (u : 𝔼 → 𝔼)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) : ℝ :=
  let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let F := fun t (w : 𝔽) => B (r t • w) + t • a
  let U := fun t w => u (F t w)
  let p₀ := fun t w => P (U t w)
  let Q := fun t w => p₀ t w - w
  let M := 75 * Real.pi / 256
  let m := (∑ i : Fin 6, α i.castSucc) / 6
  let T := (Real.sqrt 6 / (7 * M)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - m)
  let L := Matrix.toEuclideanLin T
  let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
    ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
  let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, L w⟫
  let Y := fun t => ∫ η : 𝕋, r t * ⟪Q t η, H η⟫ ∂σ
  let J := fun t => ∫ η : 𝕋, r t * (θ η * ‖Q t η‖ ^ 2) ∂σ
  54 * M * ‖T‖ ^ 2 + Real.sqrt 3 * 54 * (∫ t, Y t ∂ν) + 54 * (∫ t, J t ∂ν)

/-- The original radial form in (4A.4), before the improvement from (GP2). -/
noncomputable def selfWSTrace (u : 𝔼 → 𝔼)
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
  let T := fun z => 50.2 + 13.5 * (1 - z ^ 2) - r z * (39.6812 - 9.8865 * z ^ 2) -
    3.075 * r z + 0.684 * (1 - p ^ 2) * r z
  let T₀ := (∫ z, T z * h z ^ 2 ∂ν) + 2 * 9.8865 * (ε / M) * (∫ z, r z * z ^ 2 * h z ∂ν) -
    39.55 * ε ^ 2 / M
  T₀

end HarmonicMap
