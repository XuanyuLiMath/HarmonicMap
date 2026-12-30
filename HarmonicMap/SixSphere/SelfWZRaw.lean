module

public import HarmonicMap.SixSphere.SelfWZMean
public import HarmonicMap.SixSphere.SelfWZModel
import Mathlib.Tactic.Ring

/-!
# The raw degree-zero and model terms

III.4G.4 of `main.tex`. The constant projection gives the normalized angular mean.
Subtracting the angular model leaves exactly the strong projection in (FI27).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The three terms still present in (4C.3) and (4C.5), at a fixed height. -/
theorem self_wz_raw (p : 𝕋 → 𝔽) (hp : Continuous p)
    (y : 𝕋 → ℝ) (hy : Continuous y) (j J : 𝔽) (c d : ℝ) :
    let X := fun w : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), w⟫ : ℝ))
    let B := fun i : Fin 6 => harmonicProj 5 1 (fun η : 𝕋 => p η i - (η : 𝔽) i)
    let V := harmonicProj 5 1 y
    let y₀ := ∫ η, y η ∂σ
    (y₀ * ⟪V, X J⟫ + (c * ⟪V, X j⟫ + d * ⟪X j, V⟫)) +
      c * ⟪V, ∑ i, (j i : ℝ) • B i⟫ =
    ⟪sphereMul 5 J (harmonicProj 5 0 y), V⟫ +
      c * ⟪V, ∑ i : Fin 6, (j i : ℝ) • harmonicProj 5 1 (fun η : 𝕋 => p η i)⟫ +
      d * ⟪X j, V⟫ := by
  intro X B V y₀
  have hm : ⟪sphereMul 5 J (harmonicProj 5 0 y), V⟫ = y₀ * ⟪V, X J⟫ :=
    self_wz_mean y hy J
  have hb : ⟪V, ∑ i : Fin 6, (j i : ℝ) • harmonicProj 5 1 (fun η : 𝕋 => p η i)⟫ =
      ⟪V, ∑ i, (j i : ℝ) • B i⟫ + ⟪V, X j⟫ := self_wz_model_sum p hp y j
  rw [hm, hb]
  ring

end HarmonicMap
