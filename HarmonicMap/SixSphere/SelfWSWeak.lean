module

public import HarmonicMap.Defs.SelfComparison
public import HarmonicMap.Defs.SelfWRFour
import HarmonicMap.SixSphere.SelfAWFiveMoments
import Mathlib.Tactic.Ring

/-!
# The weak correction in the moment coordinates

III.4G.4 of `main.tex`. Identify the scalar moments of (AE) with the
last coordinates of the vector moments, and write its angular integral
using the mixed coefficient of (4C.4).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The weak correction consists of the mean cost, the spherical term and the mixed integral. -/
theorem self_ws_weak {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α₇ : ℝ) :
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let b₂ := (14 : ℝ) • (∫ ξ : 𝕊, (z ξ ^ 2 - 1 / 7) • u ξ ∂μ)
    let μ₀ := (⟪sphereAverage u, b⟫ : ℝ)
    let b₀ := (⟪b₂, b⟫ : ℝ)
    let v := μ₀ + 0.2 * b₀
    let W₀ := 10 * v
    let h₁ := 0.69 * b₀ - 3.5 * v
    let K := 0.45 * b₀ + 1.5 * v
    let d₁ : ℝ := 1.69
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let U := fun (t : ℝ) (w : 𝔽) => u (B (r t • w) + t • a)
    let p := fun t w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U t w, f i.castSucc⟫ : ℝ))
    let g := fun t (η : 𝕋) => (⟪(η : 𝔽), p t η⟫ : ℝ)
    let D := fun t (η : 𝕋) =>
      (⟪fderiv ℝ (homExt (U t)) η (p t η - g t η • (η : 𝔽)), b⟫ : ℝ)
    let K₀ := 0.45 * b₀ + 1.5 * (W₀ / 10)
    let N := fun t : ℝ => (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * (1 - t ^ 2)
    let R := fun t => ∫ η, r t *
      (selfWRSixA b₀ W₀ (t ^ 2) * g t η * ⟪U t η, b⟫ - 4 * N t * K₀ * D t η) ∂σ
    let ν := (μ).map (fun ξ : 𝕊 => z ξ)
    selfWeakCorrection u e f α₇ =
      -75 * d₁ * μ₀ * h₁ + 37 * d₁ / 14 * b₀ * K - 6.25 * h₁ ^ 2 - 27 / 49 * K ^ 2 +
      (∫ ξ : 𝕊, (α₇ * z ξ * selfWRFourB b₀ W₀ (z ξ ^ 2) -
        selfWRSixD b₀ W₀ (z ξ ^ 2)) * y ξ ^ 2 ∂μ) + 2 * (∫ t, R t ∂ν) := by
  intro a b z y b₂ μ₀ b₀ v W₀ h₁ K d₁ B r U p g D K₀ N R ν
  have hm : (∫ ξ : 𝕊, y ξ ∂μ) = μ₀ := (self_aw_five_moments hu e f).1
  have hb : 14 * (∫ ξ : 𝕊, (z ξ ^ 2 - 1 / 7) * y ξ ∂μ) = b₀ :=
    (self_aw_five_moments hu e f).2
  have hv : W₀ / 10 = v := by unfold W₀; ring
  unfold R K₀ selfWRFourB selfWRSixD selfWRSixA
  rw [hv]
  unfold h₁ K v
  rw [← hm, ← hb]
  rfl

end HarmonicMap
