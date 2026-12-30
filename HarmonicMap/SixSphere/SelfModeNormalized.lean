module

public import HarmonicMap.Defs.CurrentOperator
import HarmonicMap.SixSphere.SelfModeParseval
import Mathlib.Tactic.Positivity

/-!
# Parseval in normalized angular coordinates

III.2C.1 (2C.1), `main.tex` lines 11261–11276. The two coefficients in
the sum use different vector degrees but the same scalar degree.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

/-- The full contraction energy with its mean separated as in (2C.1). -/
theorem self_mode_normalized {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let bₙ := fun i a => harmonicProj 5 i (fun η : 𝕋 => b η a)
    let G := fun w : 𝔽 => (⟪w, b w⟫ : ℝ)
    let u := fun i : ℕ => Real.sqrt (((i : ℝ) + 1) / (2 * i + 6))
    let v := fun i : ℕ => Real.sqrt (((i : ℝ) + 3) / (2 * i + 2))
    let A := fun i => (u i)⁻¹ • ∑ a, degreeStep 5 (i + 1) a (bₙ i a)
    let L := fun i => (v (i + 2))⁻¹ • ∑ a, degreeStep 5 (i + 1) a (bₙ (i + 2) a)
    let t₀ := ∫ η : 𝕋, G η ∂σ
    HasSum (fun i : ℕ => ‖u i • A i + v (i + 2) • L i‖ ^ 2)
      ((∫ η : 𝕋, G η ^ 2 ∂σ) - t₀ ^ 2) := by
  intro bₙ G u v A L t₀
  refine (self_mode_parseval hb).congr_fun fun i => ?_
  have hu : u i ≠ 0 := by unfold u; positivity
  have hv : v (i + 2) ≠ 0 := by unfold v; positivity
  simp only [A, L, smul_smul, mul_inv_cancel₀ hu, mul_inv_cancel₀ hv, one_smul, bₙ]

end HarmonicMap
