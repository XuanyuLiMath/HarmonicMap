module

public import HarmonicMap.Defs.SelfMHBalance
public import HarmonicMap.Defs.SelfMJCost

/-!
# The comparison with constant radial potentials

III.7C.1 of `main.tex`. Any lower bound H on the trace function
can be used with the universal symmetric and skew estimates.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The even contribution with (FI5)–(FI7) and the signed linear terms of (FL2). -/
noncomputable def selfMJEven (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α : Fin 7 → ℝ) (l Rm δ hB δ₀ c C C₀ H : ℝ) : ℝ :=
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
  let E₁ := fun t => (1 / 2 : ℝ) • (D₁₁ t - D₁₁ (-t))
  let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
  let m₁ := π₀ (sphereAverage u)
  let b := π₀ ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
  let v := m₁ + (0.2 : ℝ) • b
  let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let β := δ ^ 2 / (4.52 - 2.23 * p ^ 2)
  let u₀ := hB + 0.494 * p ^ 2 * Real.sqrt g
  let h := fun t => h₀ - selfAKTrace (O t)
  let S := fun t => selfAKSym (O t) - S₀
  let N := fun t => selfAKSkew (O t)
  let h' := fun t => -selfAKTrace (E₁ t)
  let S' := fun t => selfAKSym (E₁ t)
  let N' := fun t => selfAKSkew (E₁ t)
  let U := selfLSFixed b v h₀ S₀
  let V := fun t => selfLSSource b v (h t) (S t) (N t) (h' t) (S' t) (N' t) t
  let P := fun t : ℝ => m₁ + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let Q := fun t => selfMEForm b v (P t) t (1 - 0.16) (1 - 0) (1 - 0)
    (h t) (S t) (N t) (h' t) (S' t) (N' t)
  let Z₀ := (0.54 * p + 0.025) * ‖b‖ + (0.16 * p + 0.13) * ‖v‖
  let J₀ := ∫ t, selfLAZeroLow b v (P t) t h₀ S₀ ∂ρ
  let L := ∫ t, selfMJLinear h₀ u₀ (h t) S₀ (S t) ∂ρ
  let G := ∫ t, selfLSPair (V t) (selfLTStar ρ p g δ₀ c U t) ∂ρ
  let X := selfMEFactor 1.5 C 0.16 0 0 * (‖m₁‖ ^ 2 + 3 / 16 * ‖b‖ ^ 2)
  let K := selfMJRemainder ρ p l Rm β u₀ g δ₀ c C H h S N h' S' N'
  K + ((∫ t, Q t ∂ρ) + G + L) + (J₀ + (∫ t, selfLCCost b v t ∂ρ)) -
    selfLTFixed ρ p g δ₀ c U / 4 - X - Z₀ ^ 2 / (4 * C₀) - u₀ * (h₀ ^ 2 + ‖S₀‖ ^ 2)

/-- The resulting comparison, uniform in the lower bound on the trace function. -/
def selfMJBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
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
  let ν := g / (4 * C₁)
  let ξ := g / (4 * selfLQY p g d₀ c)
  ∀ H : ℝ, (∀ z ∈ Icc (0 : ℝ) 1, H ≤ selfMIH (p ^ 2) R ν ξ z) →
    selfMJEven u e f α l R δ hB d₀ c C₁ C₀ H +
      selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w C Ps + t * selfHRFirst u e f α x ≤ 0

end HarmonicMap
