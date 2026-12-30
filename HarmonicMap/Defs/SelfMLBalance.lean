module

public import HarmonicMap.Defs.SelfMJBalance

/-!
# The skew and trace coefficients of the final comparison

III.7C.2–3 of `main.tex`. Use a specific lower bound on the
trace correction in (FI7), then include the first 11.68t
of the spherical quadratic term in both rows.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The trace and skew lower bounds and the skew Schur complement. -/
def selfMLBounds (p l R g m hB : ℝ) : Prop :=
  let y := p ^ 2
  let δ := 0.05 + 0.19 * y
  let δ₁ := 0.08 * (R + 10 * l)
  let t := (g + δ + δ₁) / (1 - m)
  let c := max (40 * m - 6.72) 0
  let C := 28 * g + 1 + 3.60 * y + 30 * δ₁
  let ν := g / (4 * C)
  let ξ := g / (4 * selfLQY p g δ c)
  let ζ := g / (4 * selfLQZ p g δ c)
  let Y := selfLQMuY p g δ c
  let N := selfLQMuN p g δ c
  let u := hB + 0.494 * y * Real.sqrt g
  let H := -5.65 + 1.80 * R + 0.098 * (14.4 * y + 9.6 * (R + 10 * l)) - 5.30 * g
  let Z := 13.24 - 3.78 * y + (5.57 + 3.27 * p) * g -
    (10.33 - 0.26 * p) * R - (4.72 - 1.26 * p) * (10 * l)
  let D := 18.5 + 7.12 * t + 0.90 * selfMGC ^ 2 / selfMGD
  let k := 0.90 * selfMGC / D
  let Q := 18.5 + 0.90 * selfMGD - 0.90 * selfMGC * k
  0.05 ≤ t ∧
    (∀ z ∈ Icc (0 : ℝ) 1, H ≤ selfMIH y R ν ξ z) ∧
    Z ≤ 19.3158 - 8.216 * y - 28.08 * l - 14 * R - u - (37 - 10 * p) * l -
      44.5 * g * Y + H + 11.68 * t ∧
    18.5 ≤ 25.7 - u - 645 * ν - (17800 / 7) * ζ - (460 / 7) * g * N + 11.68 * t ∧
    66.5 ≤ D ∧ 25 ≤ Q ∧ 0 ≤ k ∧ k ≤ 0.51

/-- Fix H by (FI29) on the singular frame and keep the weak charge in (FI6). -/
def selfMLBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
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
  let H := -5.65 + 1.80 * R + 0.098 * (14.4 * p ^ 2 + 9.6 * (R + 10 * l)) - 5.30 * g
  let B := 4.52 - 2.23 * p ^ 2
  selfMLBounds p l R g m hB ∧
    (0 < B ∧ δ ^ 2 ≤ 5.4 * (10 * l) * R ∧ δ ^ 2 / B ≤ 5.4 * (10 * l) * R / B) ∧
    selfMJEven u e f α l R δ hB d₀ c C₁ C₀ H +
      selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w C Ps + t * selfHRFirst u e f α x ≤ 0

end HarmonicMap
