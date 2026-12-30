module

public import HarmonicMap.Defs.SelfMS
public import HarmonicMap.Defs.SelfMNBalance

/-!
# The finite comparison after the last radial completion

III.6B.4 of `main.tex`. The comparison now depends only on frame
data, fixed radial polynomials and their integrals.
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

/-- The fixed contributions of the strong low moments, including (EV10). -/
noncomputable def selfMUFixed (ν : Measure ℝ) (p g δ c C C₀ h₀ u : ℝ)
    (b v m : 𝔽) (S₀ : 𝕄) : ℝ :=
  let U := selfLSFixed b v h₀ S₀
  let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let Z₀ := (0.54 * p + 0.025) * ‖b‖ + (0.16 * p + 0.13) * ‖v‖
  let J₀ := ∫ t, selfLAZeroLow b v (P t) t h₀ S₀ ∂ν
  let X := selfMEFactor 1.5 C 0.16 0 0 * (‖m‖ ^ 2 + 3 / 16 * ‖b‖ ^ 2)
  (J₀ + (∫ t, selfLCCost b v t ∂ν)) - selfLTFixed ν p g δ c U / 4 -
    X - Z₀ ^ 2 / (4 * C₀) - u * (h₀ ^ 2 + ‖S₀‖ ^ 2)

/-- The three expressions in (FL3) with the actual projected sources in (FL2). -/
noncomputable def selfMUInverse (ν : Measure ℝ) (p g δ c h₀ u : ℝ) (b v m : 𝔽)
    (S₀ : 𝕄) (X V t : ℝ) (d : Fin 6 → ℝ) : ℝ :=
  let F := selfMSForm ν p g δ c h₀ u b v m S₀
  selfMPFull ν X V t h₀ S₀ d (selfMRTrace F) (selfMRSym F) (selfMRSkew F)

/-- The finite inequality at the end of III.6B.4 on the chosen singular frame. -/
def selfMUBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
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
  let C₀ := 0.30 + 0.50 * p ^ 2
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
  let u₀ := hB + 0.494 * p ^ 2 * Real.sqrt g
  let X := 13.24 - 3.78 * p ^ 2 + (5.57 + 3.27 * p) * g -
    (10.33 - 0.26 * p) * R - (4.72 - 1.26 * p) * (10 * l)
  let V := (4.56 + 0.70 * t) * t
  let d := selfHRSource x s₀
  let m₁ := π₀ (sphereAverage u)
  selfMUInverse ν p g d₀ c h₀ u₀ b v m₁ S₀ X V t d +
    selfMUFixed ν p g d₀ c C₁ C₀ h₀ u₀ b v m₁ S₀ +
    selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w C Ps ≤ 0

end HarmonicMap
