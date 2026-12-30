module

public import HarmonicMap.Defs.SelfMU
public import HarmonicMap.Defs.SelfOF

/-!
# Comparison with the integrated source costs

III.7D.4 of `main.tex`. Cancel the joint reserve and retain
the cubic, strong and weak terms for the scalar estimates.
The two low trace coordinates are common to all later choices
of the piecewise coefficients.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Scalar lower bound for the fixed contributions after setting aside (7B.2). -/
noncomputable def selfOGFixed (p g h u C X V Y : ℝ) : ℝ :=
  let E := 0.54 * p + 0.025
  let F := 0.16 * p + 0.13
  let D := 1.2 + 2 * p ^ 2
  selfOFGain p g h X V Y - 0.017067 * C * (0.2275 * X ^ 2 - 0.4 * Y + V ^ 2) -
    (E * X + F * V) ^ 2 / D - u * (0.000413 + (6.85 / 52) ^ 2 * p ^ 2)

/-- The signed finite comparison with the diagonal square already paid from (FI12). -/
def selfOGBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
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
  let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
  let u₀ := hB + 0.494 * p ^ 2 * Real.sqrt g
  let X := 13.24 - 3.78 * p ^ 2 + (5.57 + 3.27 * p) * g -
    (10.33 - 0.26 * p) * R - (4.72 - 1.26 * p) * (10 * l)
  let d := selfHRSource x s₀
  ∃ J B : ℝ, selfOFTrace p g w ‖b‖ ‖v‖ ⟪b, v⟫ X t u₀ J B ∧
    selfOGFixed p g h₀ u₀ C₁ ‖b‖ ‖v‖ ⟪b, v⟫ -
      (selfOFWeight t * t * ‖selfMOCubic d‖ ^ 2 + selfOFDebit p g t u₀ ‖b‖ ‖v‖ ⟪b, v⟫ +
        selfOFT p g X t J B) +
      selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w C Ps ≤ 0

end HarmonicMap
