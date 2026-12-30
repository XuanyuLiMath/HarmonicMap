module

public import HarmonicMap.Defs.SelfHK
public import HarmonicMap.SixSphere.SelfFLFrame

/-!
# The scalar remainder at the chosen spherical scale

III.5H and III.6A.1 of `main.tex`. Use the frame identity for R to replace the
weak moment expression wherever it occurs in the scalar terms.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Apply (LP) and (FL1) to the same scalar correction as (RE12). -/
theorem self_hk_scalar (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α x : Fin 7 → ℝ) :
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
    let d₀ := 0.05 + 0.19 * p ^ 2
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
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    0 < s₀ → s₀ ≤ 1 → (1 - s₀) / s₀ ≤ 0.044 →
    0 ≤ ℓ → ℓ ≤ 0.10 → l = s₀ * ℓ → 0 ≤ ε → ε ≤ 0.01465 + 0.040 * ℓ →
    0 ≤ w → w ≤ 0.059 →
    (0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l →
    selfWRSixR β (10 * (y₀ + 0.2 * β)) = R ∧ selfWSScale u e f α = a₀ ∧ 0.01 ≤ d ∧
    selfFLValue b v ‖S₀‖ β y₀ ‖sphereAverage u‖ l ℓ w C Ps ≤
      selfHKScalar u e f α d + t * selfHRCorrection u e f x γ - 0.0165 * t * l := by
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l d₀ δ₁ a₀ d s₀ ℓ w m c γ t C M D Ps ε hs hs' hz hl hl'
    he hε hε' hw hw' h₄
  obtain ⟨-, hr, ha, hd, -, -, -, -, -, hf⟩ :=
    self_fl_frame u e f α x C hs hs' hz hl hl' he hε hε' hw hw' h₄
  refine ⟨hr, ha, hd, ?_⟩
  dsimp only [selfHKScalar]
  rw [hr]
  exact hf

end HarmonicMap
