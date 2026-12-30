module

public import HarmonicMap.Defs.SelfLJ
public import HarmonicMap.Defs.SelfLM

/-!
# The comparison with three explicit angular columns

III.6B.2 of `main.tex`. Apply (EV5) before eliminating the two
sources. Only the lowering column requires a separate check
of positivity since it has the largest slope.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The even comparison with the two sources kept for (EV7) and (EV10). -/
noncomputable def selfLMEven (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α : Fin 7 → ℝ) (l Rm δ hB δ₀ c τ w C C₀ : ℝ) : ℝ :=
  let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let M₀ := 75 * Real.pi / 256
  let m := (∑ i : Fin 6, α i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
  let p := 52 * ‖S₀‖ / 6.85
  let F := fun (z : ℝ) (η : 𝕋) => ι (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
  let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
  let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
  let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
  let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
  let h₀ := ε / M₀
  let S := fun t => selfAKSym (O t)
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let E₁ := fun t => (1 / 2 : ℝ) • (D₁₁ t - D₁₁ (-t))
  let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
  let m₁ := π₀ (sphereAverage u)
  let b := π₀ ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
  let v := m₁ + (0.2 : ℝ) • b
  let q := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪u (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ)) - w
  let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
  let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
  let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let β := δ ^ 2 / (4.52 - 2.23 * p ^ 2)
  let U₂ := fun z => selfETForm (O z) (E₁ z) S₀ h₀ p l Rm β
    (hB + 0.494 * p ^ 2 * Real.sqrt g) (r z)
  let W := fun t => selfLDSource b v (h₀ - selfAKTrace (O t)) (S t - S₀) (selfAKSkew (O t))
    (-selfAKTrace (E₁ t)) (selfAKSym (E₁ t)) (selfAKSkew (E₁ t)) t (B t)
  selfLJMean u e f α w C C₀ + selfLMBound ρ p g δ₀ c τ B +
    (∫ t, selfLCLow b v h₀ S₀ t (B t) ∂ρ) + (∫ t, W t ∂ρ) +
    (∫ t, U₂ t ∂ρ) + (∫ t, selfLCCost b v t ∂ρ)

/-- The full comparison for all weights allowed by (6B.2) and (EV5). -/
def selfLMBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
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
  let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R))
  let δ₁ := 0.08 * (R + 10 * l)
  let a₀ := g + d₀ + δ₁
  let d := 0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.15 * δ₁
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
  ∀ τ ζ C₁ C₀ : ℝ, 0 < τ → 1 < ζ → 0 < C₁ → 0 < C₀ →
    C₁ + C₀ ≤ 36 * (a₀ - d) + 2.2 - 2.2 * χ - 15.25 * l * R - 1.406 * p ^ 2 / τ →
    τ < 6.1136 → 0 < selfLKW (selfLLLY p g τ) (6.1136 - τ) →
    selfLMEven u e f α l R δ hB d₀ c τ ζ C₁ C₀ +
      selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w C Ps + t * selfHRFirst u e f α x ≤ 0

end HarmonicMap
