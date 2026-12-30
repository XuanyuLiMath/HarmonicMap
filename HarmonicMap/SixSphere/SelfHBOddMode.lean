module

public import HarmonicMap.Defs.SelfHBForm
public import HarmonicMap.SixSphere.SelfHBInput
public import HarmonicMap.SixSphere.SelfHTModeRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Allocation of the odd quadratic

III.5D.3 of `main.tex`. Keep the kinetic term for (OC2)
and the remainder of the two potentials for (OC3) and (OC4).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem hb_odd_scalar {p r M Y A : ℝ} (hp : p ≤ 1) (hr : 0 ≤ r)
    (hy : 0 ≤ Y) (ha : 0 ≤ A) (hm : A + Y ≤ M) :
    let s := r ^ 2
    let N := M - A - Y
    selfOCZ r * A + (selfOCZ r + 6.12 + 12.67 * s) * N + selfOCY r * Y +
      2.40 * M + (1.4 * Y + 5.6 * M) ≤
      (selfHBY p r + (32.37 + 24.07 * s)) * Y +
      (selfHBZ p r + (21.37 + 18.79 * s)) * (M - Y) + (6.12 + 12.67 * s) * N := by
  intro s N
  obtain ⟨h₁, h₂⟩ := self_hb_odd hp hr
  have hz : 0 ≤ M - Y := by linarith only [ha, hm]
  unfold s N
  linarith only [mul_le_mul_of_nonneg_right h₁ hy, mul_le_mul_of_nonneg_right h₂ hz]

/-- The odd potentials for (OC3) and (OC4) after reserving (OC1) and (OC2). -/
theorem self_hb_odd_mode {p r : ℝ} (hp : p ≤ 1) (hr : 0 ≤ r)
    {b : 𝓑} (hb : ∀ i, b i ∈ sphericalHarmonic 5 2) (T : 𝓑) :
    let s := r ^ 2
    let P := (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (b k)
    let L := (selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (b k)
    let M := ∑ k, ‖b k‖ ^ 2
    let W := selfOCZ r * ‖P‖ ^ 2 + (selfOCZ r + 6.12 + 12.67 * s) *
      (M - ‖P‖ ^ 2 - ‖L‖ ^ 2) + selfOCY r * ‖L‖ ^ 2
    W + 2.40 * M + (1.4 * ‖L‖ ^ 2 + 5.6 * M) +
      (6.3536 + 1.14 * s) * (∑ k, ‖T k‖ ^ 2) ≤ selfHBForm true p r b T := by
  intro s P L M W
  have hm : ‖P‖ ^ 2 + ‖L‖ ^ 2 ≤ M := self_ht_mode_mass 1 hb
  simp only [selfHBForm, ↓reduceIte, sub_zero]
  exact add_le_add_left (hb_odd_scalar hp hr (sq_nonneg _) (sq_nonneg _) hm) _

end HarmonicMap
