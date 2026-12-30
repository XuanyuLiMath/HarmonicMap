module

public import HarmonicMap.Defs.SelfLM
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Continuous linear maps for the three angular columns

III.6B.2 of `main.tex`, (EV5). Each normalized scalar coordinate is
a sum of degree steps. Removing both embedded coordinates gives the
six entries of the tangential field.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The lowering, raising and tangential maps on the full angular array. -/
theorem self_lm_maps :
    ∃ (Y A : 𝓑 →L[ℝ] 𝓛) (N : Fin 6 → 𝓑 →L[ℝ] 𝓛),
      (∀ B, Y B = selfLBLower B) ∧ (∀ B, A B = selfLBUpper B) ∧
      ∀ i B, N i B = selfLMTangent B i := by
  let T (j : ℕ) (i : Fin 6) : 𝓑 →L[ℝ] 𝓛 :=
    (degreeStep 5 j i).comp (ContinuousLinearMap.proj i)
  let Q (j : ℕ) (r : ℝ) : 𝓑 →L[ℝ] 𝓛 := r⁻¹ • ∑ i, T j i
  have hQ (j : ℕ) (r : ℝ) (B : 𝓑) : Q j r B = r⁻¹ • ∑ i, degreeStep 5 j i (B i) := by
    change r⁻¹ • (∑ i, T j i) B = _
    rw [FunLike.coe_sum, Finset.sum_apply]
    rfl
  let Y := Q 1 (selfModeV 2)
  let A := Q 3 (selfModeU 2)
  let N (i : Fin 6) : 𝓑 →L[ℝ] 𝓛 := ContinuousLinearMap.proj i -
    ((selfModeU 2)⁻¹ • (degreeStep 5 2 i).comp A +
     (selfModeV 2)⁻¹ • (degreeStep 5 2 i).comp Y)
  have hY : ∀ B, Y B = selfLBLower B := hQ 1 (selfModeV 2)
  have hA : ∀ B, A B = selfLBUpper B := hQ 3 (selfModeU 2)
  refine ⟨Y, A, N, hY, hA, fun i B => ?_⟩
  change B i - (selfModeEmbed 2 (selfModeU 2) (A B) i +
    selfModeEmbed 2 (selfModeV 2) (Y B) i) = _
  rw [hA, hY]
  rfl

end HarmonicMap
