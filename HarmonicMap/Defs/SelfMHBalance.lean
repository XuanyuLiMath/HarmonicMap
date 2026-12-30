module

public import HarmonicMap.Defs.SelfMFBalance

/-!
# Fixed coefficients in the even comparison

III.7A.1, III.7B and III.7C.1 of `main.tex`. The strong moment
and the weak coordinate determine both costs and all the weights.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The bounds in (FR4) with the allowance for (FI18). -/
def selfMHBounds (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b m : 𝔼) (p l : ℝ) : Prop :=
  let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  let y := (⟪b, f (Fin.last 6)⟫ : ℝ)
  let m₀ := (⟪m, f (Fin.last 6)⟫ : ℝ)
  let R := (0.15 * y ^ 2 + 6.5 * m₀ ^ 2) / 0.03857
  let r := (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) / 0.03857
  let v := P m + (0.2 : ℝ) • P b
  let g := 20 * ‖P b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let j := (0.74 : ℝ) • P b - (4.25 : ℝ) • v
  let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R))
  let δ₁ := 0.08 * (R + 10 * l)
  let a := g + (0.05 + 0.19 * p ^ 2) + δ₁
  let d := 0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.15 * δ₁
  let C := 28 * g + 1 + 3.60 * p ^ 2 + 30 * δ₁
  let C₀ := 0.30 + 0.50 * p ^ 2
  0 ≤ R ∧ 0 ≤ r ∧ 0.114 * g ≤ r ∧ r ≤ 1.03 * g ∧
    ‖j‖ ^ 2 ≤ 0.11030 * r ∧ ‖j‖ ^ 2 ≤ 0.092 * g ∧
    r + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l ∧
    r + R ≤ 0.954 - 0.228 * p ^ 2 - 0.241 * (10 * l) ∧
    14.4 * p ^ 2 + 9.6 * (R + 10 * l) ≤ 25.2 ∧ R + 10 * l ≤ 1.734 ∧
    0 < 1 - 1.63 * l - R ∧ χ ≤ r / (1 - 1.63 * l - R) ∧
    0.5016 * p ^ 2 ≤ 2.2 - 2.2 * χ - 15.25 * l * R ∧
    0 < C ∧ 0 < C₀ ∧ C ≤ 28 * g + 7.3 ∧
    C + C₀ + (0.068 + 0.08 * g + 0.0441 * p ^ 2 + 0.6 * δ₁) ≤
      36 * (a - d) + 2.2 - 2.2 * χ - 15.25 * l * R - 1.406 * p ^ 2 / 0.8 ∧
    C + C₀ ≤ 36 * (a - d) + 2.2 - 2.2 * χ - 15.25 * l * R - 1.406 * p ^ 2 / 0.8

/-- Use (FI18), the weights of (FI5), and a trace fraction of .16 in (6B.6). -/
def selfMHBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α x : Fin 7 → ℝ) : Prop :=
  let M₀ := 75 * Real.pi / 256
  let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
  let p := 52 * ‖S₀‖ / 6.85
  let a := e (Fin.last 6)
  let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  let b := π₀ b₀
  let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
  let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let β := (⟪b₀, f (Fin.last 6)⟫ : ℝ)
  let y₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
  let R := (0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857
  let l := α (Fin.last 6) ^ 2
  let δ := α (Fin.last 6) * (β + 95 * y₀)
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let hB := min (min (1 + 0.60 * g)
    (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2))
    (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))
  let d₀ := 0.05 + 0.19 * p ^ 2
  let δ₁ := 0.08 * (R + 10 * l)
  let a₀ := g + d₀ + δ₁
  let s₀ := firstHarmonicMass u
  let ℓ := x (Fin.last 6)
  let w := spread x - (1 - ℓ) ^ 2 / 6
  let m := Real.sqrt w
  let c := max (40 * m - 6.72) 0
  let γ := 12.48 - c
  let t := a₀ / (1 - m)
  let C := selfHRK x s₀
  let M := fun i => ⟪sphereAverage u, f i⟫
  let D := fun i => ⟪b₀, f i⟫
  let Ps := selfREPenalty ℓ w (γ * (1 - m)) 13.25 (selfStrongMoment M) (selfStrongMoment D)
  let C₁ := 28 * g + 1 + 3.60 * p ^ 2 + 30 * δ₁
  let C₀ := 0.30 + 0.50 * p ^ 2
  selfMFEven u e f α l R δ hB d₀ c 1.5 2 C₁ C₀ 0.16 0 0 +
    selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w C Ps + t * selfHRFirst u e f α x ≤ 0

end HarmonicMap
