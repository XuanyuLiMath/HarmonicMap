module

public import HarmonicMap.Defs.SelfLDBalance
public import HarmonicMap.Defs.SelfLG
public import HarmonicMap.Defs.SelfLH

/-!
# The lower bound after eliminating the high mean

III.6B.1 of `main.tex`. Both linear terms in the polynomial
mean and the projection credit in (EV1) remain signed. The
subtraction from (EV3) is recorded with the angular quadratic.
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

/-- The contribution from (EV1)–(EV2), the fixed polynomial pairing and (6B.3). -/
noncomputable def selfLJMean (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α : Fin 7 → ℝ) (w C C₀ : ℝ) : ℝ :=
  let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
  let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
  let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    ⟪conformalField u a (Z z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
  let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
  let E₁ := fun z => (1 / 2 : ℝ) • (D₁₁ z - D₁₁ (-z))
  let M₀ := 75 * Real.pi / 256
  let m := (∑ i : Fin 6, α i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
  let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let J := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
  let m₁ := J (sphereAverage u)
  let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
  let v := m₁ + (0.2 : ℝ) • b
  let U := fun t : ℝ => m₁ + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let h := fun t => h₀ - selfAKTrace (O t)
  let S := fun t => selfAKSym (O t) - S₀
  let N := fun t => selfAKSkew (O t)
  let h' := fun t => -selfAKTrace (E₁ t)
  let S' := fun t => selfAKSym (E₁ t)
  let N' := fun t => selfAKSkew (E₁ t)
  let H := fun B V t => selfLFTrace B V t (h t) (h' t)
  let T := fun B V t => selfLFSym B V t (S t) (S' t)
  let R := fun B V t => selfLFSkew B V t (N t) (N' t)
  let P := fun B V => selfLEProj ν (H B V)
  let A := fun B V => selfLEMat ν (T B V)
  let D := fun B V => selfLEMat ν (R B V)
  let K := fun t => selfLEPair w (P 1 0 t) (P 0 1 t) (A 1 0 t) (D 1 0 t) (A 0 1 t) (D 0 1 t)
  let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let Q := fun t => selfLFForm b v (U t) t (h t) (S t) (N t) (h' t) (S' t) (N' t)
  let s := fun t : ℝ => 1 - t ^ 2
  let B := fun t => 6.3536 + 1.14 * s t
  let E := (∫ t, B t * h' t ^ 2 ∂ν) - 50.2 * (∫ t, h t ^ 2 ∂ν) -
    13.5 * (∫ t, s t * h t ^ 2 ∂ν)
  let I := (∫ t, B t * ‖S' t‖ ^ 2 ∂ν) - 50.2 * (∫ t, ‖S t‖ ^ 2 ∂ν) -
    13.5 * (∫ t, s t * ‖S t‖ ^ 2 ∂ν)
  let J₁ := (∫ t, B t * ‖N' t‖ ^ 2 ∂ν) - 50.2 * (∫ t, ‖N t‖ ^ 2 ∂ν) -
    13.5 * (∫ t, s t * ‖N t‖ ^ 2 ∂ν)
  let wR := w / (w - 1)
  let wN := 5 * wR / (5 * wR - 3)
  let L₀ := w * (8.30 * 1 * E + ∫ t, selfLGTrace (t ^ 2) * h t ^ 2 ∂ν) +
    wR * (8.30 * 0.2 * I + ∫ t, selfLGSym (t ^ 2) * ‖S t‖ ^ 2 ∂ν) +
    wN * (8.30 * 0.12 * J₁ + ∫ t, selfLGSkew (t ^ 2) * ‖N t‖ ^ 2 ∂ν)
  let p := 52 * ‖S₀‖ / 6.85
  let Z₀ := (0.54 * p + 0.025) * ‖b‖ + (0.16 * p + 0.13) * ‖v‖
  let J₀ := ∫ t, selfLAZeroLow b v (U t) t h₀ S₀ ∂ν
  (-g) / (4 * C) * (L₀ - (∫ t, K t ∂ν)) + (∫ t, Q t ∂ν) + J₀ - Z₀ ^ 2 / (4 * C₀)

/-- The remaining even terms, with the full cost of (EV3) subtracted. -/
noncomputable def selfLJEven (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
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
  let W := fun t => selfLDSource b v (h₀ - selfAKTrace (O t)) (S t - S₀) (selfAKSkew (O t))
    (-selfAKTrace (E₁ t)) (selfAKSym (E₁ t)) (selfAKSkew (E₁ t)) t (B t)
  selfLJMean u e f α w C C₀ - τ * selfLHCost ρ B T +
    (∫ t, F₂ t ∂ρ) + (∫ t, selfLCPure (B t) (T t) ∂ρ) +
    (∫ t, selfLCLow b v h₀ S₀ t (B t) ∂ρ) + (∫ t, W t ∂ρ) +
    (∫ t, U₂ t ∂ρ) + (∫ t, selfLCCost b v t ∂ρ)

/-- The full comparison for every choice of weights allowed by (6B.2). -/
def selfLJBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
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
    selfLJEven u e f α l R δ hB d₀ c τ ζ C₁ C₀ +
      selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w C Ps + t * selfHRFirst u e f α x ≤ 0

end HarmonicMap
