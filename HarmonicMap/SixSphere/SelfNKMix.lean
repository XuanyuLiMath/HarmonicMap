module

public import HarmonicMap.SixSphere.SelfNKLine
public import HarmonicMap.SixSphere.SelfNKRaise
public import HarmonicMap.SixSphere.SelfNKTangent
public import HarmonicMap.SixSphere.SelfNKSkew
import Mathlib.Tactic.Ring

/-!
# Collecting the six angular products

III.7B.5 of `main.tex`. The varying skew source carries one minus
sign on the lowering column and none on the tangential column.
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

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- Evaluate both the shift and its weighted derivative with the six signed pairs. -/
theorem self_nk_mix (S : 𝕄) (b v : 𝔽) (h : ℝ) (T N : 𝕄)
    (u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡) (H₁ H₂ R₁ R₂ A₁ A₂ B₁ B₂ L₁ L₂ D₁ D₂ : ℝ × ℝ)
    (t : ℝ) :
    let F := fun (f : 𝓡 → ℝ → ℝ) x y => f x t • b + f y t • v
    let E := fun (g : ℝ × ℝ → ℝ) (f : 𝓡 → ℝ → ℝ) =>
      let G := fun x y => g x • b + g y • v
      selfNIEval S h T N (G H₁ H₂) (G R₁ R₂) (G A₁ A₂) (G B₁ B₂) (G L₁ L₂) (G D₁ D₂)
        (F f u₁ u₂ + toEuclideanLin S (F f v₁ v₂)) (F f j₁ j₂) (F f k₁ k₂)
    let w := fun p => selfNJWeights p t
    E Prod.fst selfNGValue - t * E Prod.snd selfNGDeriv =
      selfNKForm S b v h T N u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂
        (w H₁) (w H₂) (w R₁) (w R₂) (w A₁) (w A₂)
        (w B₁) (w B₂) (w L₁) (w L₂) (w D₁) (w D₂) := by
  intro F E w
  dsimp only [E, F, w, selfNKForm, selfNIEval]
  rw [← self_nk_line S b v LinearMap.id H₁ H₂ u₁ u₂ v₁ v₂ t,
    ← self_nk_line S b v (toEuclideanLin T) R₁ R₂ u₁ u₂ v₁ v₂ t,
    ← self_nk_raise S T b v A₁ A₂ j₁ j₂ t, ← self_nk_tangent S T b v B₁ B₂ k₁ k₂ t,
    ← self_nk_line S b v (toEuclideanLin N) L₁ L₂ u₁ u₂ v₁ v₂ t,
    ← self_nk_skew S N b v D₁ D₂ k₁ k₂ t]
  simp only [LinearMap.id_apply]
  ring

end HarmonicMap
