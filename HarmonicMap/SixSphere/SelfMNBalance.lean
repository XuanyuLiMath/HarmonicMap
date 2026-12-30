module

public import HarmonicMap.SixSphere.SelfMNBounds

/-!
# The symmetric bound on the singular frame

III.7C.4 of `main.tex`. Use the moment data on
the frame already chosen for the trace and skew estimates.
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Apply the three estimates on a single singular frame. -/
theorem self_mn_balance
    {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (h : selfMLBalance u e f α x)
    (hb :
      let M₀ := 75 * Real.pi / 256
      let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
      let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
      let p := 52 * ‖S₀‖ / 6.85
      let a := e (Fin.last 6)
      let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
      selfMHBounds f b₀ (sphereAverage u) p (α (Fin.last 6) ^ 2))
    (hw :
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
       let m := Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
       selfMIParameters p l R g m) :
    selfMNBalance u e f α x := by
  unfold selfMNBalance
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l δ j hB ℓ w m
  obtain ⟨-, hr, hr', -, -, -, h₁, h₂, hT, -⟩ := hb
  obtain ⟨h₀, ⟨-, -, he⟩, -⟩ := h
  exact self_mn_bounds hw h₀ hr hr' h₁ h₂ hT (min_le_right _ _) he

end HarmonicMap
