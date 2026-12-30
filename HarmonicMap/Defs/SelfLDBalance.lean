module

public import HarmonicMap.Defs.SelfHK
public import HarmonicMap.Defs.SelfLAZero
public import HarmonicMap.Defs.SelfLCTerms
public import HarmonicMap.Defs.SelfLD

/-!
# The even comparison after identifying the sources

III.6A of `main.tex`. All terms are evaluated at a single link.
The varying interaction uses the derivative on the linear inputs
as in (6A.3). Its adjoint uses the derivative on the quadratic.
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

/-- Even terms before eliminating the high mean, the quadratic and the linear coefficients. -/
noncomputable def selfLDEven (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α : Fin 7 → ℝ) (l Rm δ hB δ₀ c a₀ d₀ q₀ : ℝ) : ℝ :=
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
  let d := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪conformalField u a (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ))
  let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
  let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
  let T := fun z k => harmonicProj 5 2 (fun η : 𝕋 => D z η k)
  let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let β := δ ^ 2 / (4.52 - 2.23 * p ^ 2)
  let U₂ := fun z => selfETForm (O z) (E₁ z) S₀ h₀ p l Rm β
    (hB + 0.494 * p ^ 2 * Real.sqrt g) (r z)
  let F₂ := fun z => selfECForm p (r z) g δ₀ c (B z) (T z)
  let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (F t η), f i.castSucc⟫ : ℝ) ∂σ)
  let N := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (F t η), f i.castSucc⟫ : ℝ) ∂σ
  let A := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
  let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
  let P := fun t : ℝ => m₁ + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let Y := fun t => A t - P t
  let Z := fun t => X t - (21 / 4 * t * (1 - t ^ 2)) • b
  let E := ∫ t, ‖Z t‖ ^ 2 / (1 - t ^ 2) ∂ρ
  let M := ∫ t, ‖Y t‖ ^ 2 ∂ρ
  let L := fun t => selfLAZeroLow b v (A t) t h₀ S₀
  let H := fun t => selfLAZeroHigh b v (A t) (X t) t (h₀ - selfAKTrace (O t))
    (S t - S₀) (selfAKSkew (O t))
  let W := fun t => selfLDSource b v (h₀ - selfAKTrace (O t)) (S t - S₀) (selfAKSkew (O t))
    (-selfAKTrace (E₁ t)) (selfAKSym (E₁ t)) (selfAKSkew (E₁ t)) t (B t)
  (a₀ - d₀) * E + (2.2 - q₀ - 15.25 * l * Rm) * M +
    (∫ t, L t ∂ρ) + (∫ t, H t ∂ρ) + (∫ t, selfLCHigh S₀ (Y t) t (B t) ∂ρ) +
    (∫ t, F₂ t ∂ρ) + (∫ t, selfLCPure (B t) (T t) ∂ρ) +
    (∫ t, selfLCLow b v h₀ S₀ t (B t) ∂ρ) + (∫ t, W t ∂ρ) +
    (∫ t, U₂ t ∂ρ) + (∫ t, selfLCCost b v t ∂ρ)

/-- Full lower bound of III.6A, with the sources in (EV9) and (6A.3) displayed. -/
def selfLDBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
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
  selfLDEven u e f α l R δ hB d₀ c a₀ d (2.2 * χ) +
    selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w C Ps + t * selfHRFirst u e f α x ≤ 0

end HarmonicMap
