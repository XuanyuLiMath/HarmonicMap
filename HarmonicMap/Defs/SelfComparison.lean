module

public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.Defs.SixSphereArray
public import HarmonicMap.Defs.GradInner
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Integrated terms in the self-link comparison

III.2B.4, `main.tex` lines 11179–11200. The formulas use the
normalized sphere measures, the signed height law on the source
and the first six coordinates of the target frame.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The right side of (W7), with the axial contribution outside the height integral. -/
noncomputable def selfTrialDifference (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α₇ : ℝ) : ℝ :=
  let e₇ := e (Fin.last 6)
  let a : ℝ := 0.68
  let d : ℝ := 1.69
  let Λ : ℝ := 5 - (9 / 4) * a / (1 + 0.10 / 4)
  let b := f (Fin.last 6)
  let F := conformalField u e₇
  let G := ∫ ξ : 𝕊, ‖F ξ‖ ^ 2 ∂μ
  let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
  let c := d ^ 2 / 11
  let C₀ := 4 * d ^ 2 - 2.25 * a ^ 2 - c
  let V₇ := d * (13.5 + 6 * Λ / 1.1)
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), e₇⟫ : ℝ))
  let Ξ := fun t : ℝ =>
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let s := 1 - t ^ 2
    let ρ := Real.sqrt s
    let ξ := fun w => B (ρ • w) + t • e₇
    let U := fun w => u (ξ w)
    let P₀ := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    let p := fun w => P₀ (U w)
    let q := fun w => p w - w
    let g := fun w => (⟪w, p w⟫ : ℝ)
    let v := fun w => p w - g w • w
    let y₀ := fun w => y (ξ w)
    let P := fun w => (⟪fderiv ℝ (homExt U) w (v w), b⟫ : ℝ)
    let κ := 1 + 0.10 * t ^ 2
    let J₀ := s * (5.25 * κ ^ 2 - 4 * 0.10 * t ^ 2 * κ + 4 * 0.10 ^ 2 * t ^ 2 * s)
    let A := 5 / 4 * C₀ + 1.14 * (1 - 7 * t ^ 2)
    let B₁ := 3 / 4 * C₀ + 2.25 * a ^ 2 - 2 * 1.14 + 1.14 * s
    let D₀ := ρ * (39.6812 - 9.8865 * t ^ 2)
    let U₀ := 26.25 * κ + 10 * 0.10 * s + 5 * 2.25 * a * 0.10 / (4 + 0.10)
    let W₀ := -2 * 2.25 * a * 0.10 / (4 + 0.10)
    let V := -5 * A - 6.25 * c - D₀ + 5 * J₀ - 21 * κ ^ 2 + 22.5 * a * κ
    let lam := 5.1 * κ ^ 2 - 4.5 * a * κ
    ∫ η : 𝕋, (B₁ * ‖P₀ (F (ξ η))‖ ^ 2 +
      A * (gradNormSq (homExt q) η - 5 * ‖q η‖ ^ 2) +
      lam * ⟪q η, currentOperator q η - (5 : ℝ) • q η⟫ -
      D₀ * ‖q η‖ ^ 2 + 5.1 * J₀ * ‖v η‖ ^ 2) +
      (B₁ * ⟪F (ξ η), b⟫ ^ 2 + A * gradNormSq (homExt y₀) η +
        3 * c * gradNormSq (homExt y) (ξ η) + V * y₀ η ^ 2) -
      α₇ ^ 2 * ((5 + 26.25 * t ^ 2) * y₀ η ^ 2) -
      2 * α₇ * (ρ * t * (U₀ * g η * y₀ η + W₀ * P η)) ∂σ
  (∫ t, Ξ t ∂ν) + α₇ ^ 2 * (2 * V₇ / 7 - 1.75 - Λ ^ 2 * G / (1.1 * 2.25))

/-- The correction (AE) from the two weak moments. -/
noncomputable def selfWeakCorrection (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α₇ : ℝ) : ℝ :=
  let a := e (Fin.last 6)
  let b := f (Fin.last 6)
  let c : ℝ := 0.68
  let d : ℝ := 1.69
  let b₀ : ℝ := 0.10
  let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
  let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
  let q := fun ξ => z ξ ^ 2 - 1 / 7
  let s := fun ξ => 1 - z ξ ^ 2
  let μy := ∫ ξ : 𝕊, y ξ ∂μ
  let by₀ := 14 * ∫ ξ : 𝕊, q ξ * y ξ ∂μ
  let vy := μy + 0.2 * by₀
  let h := 0.69 * by₀ - 3.5 * vy
  let K := 0.45 * by₀ + 1.5 * vy
  let w := fun ξ => h + q ξ * K
  let Dw := fun ξ => 31.25 * w ξ ^ 2 + 20 * z ξ ^ 2 * s ξ * K ^ 2
  let Bw := fun ξ => 62.5 * w ξ + 20 * s ξ * K
  let ν := (μ).map (fun ξ : 𝕊 => z ξ)
  let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let F := fun t w => B (r t • w) + t • a
  let U := fun t w => u (F t w)
  let p := fun t w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U t w, f i.castSucc⟫ : ℝ))
  let g := fun t w => (⟪w, p t w⟫ : ℝ)
  let P := fun t w =>
    (⟪fderiv ℝ (homExt (U t)) w (p t w - g t w • w), b⟫ : ℝ)
  let N₀ := fun t : ℝ => (5 - 2.25 * c + 5 * b₀) / 3 - b₀ * (1 - t ^ 2)
  let κ := fun t : ℝ => 1 + b₀ * t ^ 2
  let L₀ := fun t : ℝ => (21.25 * t ^ 2 - 31.25 / 7) * κ t + 20 * b₀ * t ^ 2 * (1 - t ^ 2)
  let A₀ := fun t : ℝ => 31.25 * κ t * h + (L₀ t + 10 * N₀ t) * K
  let Ξ := fun t : ℝ => ∫ η : 𝕋, r t *
    (A₀ t * g t η * y (F t η) - 4 * N₀ t * K * P t η) ∂σ
  (-75 : ℝ) * d * μy * h + 37 * d / 14 * by₀ * K - 6.25 * h ^ 2 - 27 / 49 * K ^ 2 +
    (∫ ξ : 𝕊, (α₇ * z ξ * Bw ξ - Dw ξ) * y ξ ^ 2 ∂μ) + 2 * ∫ t, Ξ t ∂ν

/-- The linear and adjacent parts of the strong correction (2B.2), in that order. -/
noncomputable def selfStrongTerms (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    ℝ × ℝ :=
  let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let a' := f (Fin.last 6)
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
  let y := fun t w => (⟪U t w, a'⟫ : ℝ)
  let Q := fun t w => p₀ t w - w
  let N := fun t w => ‖Q t w‖ ^ 2 + y t w ^ 2
  let M := fun t => 63.75 * (1 + 0.10 * t ^ 2) * r t
  let L := fun t : ℝ => (29.71 - 18.175 * t ^ 2) * (1 - t ^ 2)
  let d := fun t : ℝ => (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
  let D := fun t : ℝ => (13 + 6 * t ^ 2) • b + (16 : ℝ) • v
  let P := fun t : ℝ => (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
  let J := fun t => E t - (10 : ℝ) • d t + P t - M t • j + L t • j
  let Adj := fun t w => 1 / 2 * ⟪w, J t⟫ * N t w +
    ⟪Q t w, M t • j + P t - (8 : ℝ) • d t⟫ * (g₀ t w - 1) +
    2 * ⟪Q t w, d t⟫ * Tr t w - 2 * t * ⟪Q t w, D t⟫ * G₀ t w
  let f₀ := fun t => ∫ η : 𝕋, Q t η ∂σ
  let G₁ := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), Q t η⟫ : ℝ) • (η : 𝔽) ∂σ
  let l := fun t => -2 * (8.67 + 1.02 * t ^ 2) * ⟪f₀ t, j⟫ +
    (⟪f₀ t, M t • j + P t⟫ + ⟪G₁ t, E t⟫)
  let L₁ := -75 * 1.69 * ⟪m, j⟫ + ∫ t, l t ∂ν
  let L₂ := ∫ t, ∫ η : 𝕋, Adj t η ∂σ ∂ν
  (L₁, L₂)

/-- The last line of (AX5) for the spread matrix S₀, with its norm absorbed into both tests. -/
noncomputable def selfSpreadCorrection (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (S₀ : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let a' := f (Fin.last 6)
  let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let F := fun t (w : 𝔽) => B (r t • w) + t • a
  let U := fun t w => u (F t w)
  let p₀ := fun t w => P (U t w)
  let y := fun t w => (⟪U t w, a'⟫ : ℝ)
  let Q := fun t w => p₀ t w - w
  let N := fun t w => ‖Q t w‖ ^ 2 + y t w ^ 2
  let L := Matrix.toEuclideanLin S₀
  let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
    ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
  let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, L w⟫
  let Y := fun t => ∫ η : 𝕋, r t * ⟪Q t η, H η⟫ ∂σ
  let Z := fun t => ∫ η : 𝕋, r t * (θ η * N t η) ∂σ
  54 * (75 * Real.pi / 256) * ‖S₀‖ ^ 2 +
    Real.sqrt 3 * 54 * (∫ t, Y t ∂ν) + 54 * (∫ t, Z t ∂ν)

end HarmonicMap
