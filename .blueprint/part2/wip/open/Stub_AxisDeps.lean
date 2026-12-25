module

public import P2.AxisIntegrability
public import P2.AxisInequalities

/-!
# Cross-term axis integrability

The sibling files `AxisIntegrability` (D4) and `AxisInequalities` (D6, D7a, D7b) supply the diagonal
length-moment facts. This file adds the one missing off-diagonal integrability, `ξ_i ξ_j / φ`,
deduced from the two coordinate integrabilities via `|ξ_i ξ_j| ≤ (ξ_i² + ξ_j²)/2`.

(The modules downstream reach the diagonal facts transitively through this `public import`;
rename this file to e.g. `AxisCrossMoment.lean` on integration.)
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- Integrability of `ξ_i ξ_j / φ`, derived from the coordinate integrabilities. -/
theorem axis_mul_div_integrable (hx : ∀ i, 0 ≤ x i)
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hx2 : 0 < x 2) (i j : Fin 7) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) i * (ξ : 𝔼 6) j / firstLength x ξ) (sphereMeasure (𝔼 6)) := by
  have hA := integrable_coordSq_div_firstLength hx hx0 hx1 hx2 i
  have hB := integrable_coordSq_div_firstLength hx hx0 hx1 hx2 j
  have hg : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      1 / 2 * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6))
        + 1 / 2 * ((ξ : 𝔼 6) j ^ 2 / firstLength x (ξ : 𝔼 6))) (sphereMeasure (𝔼 6)) :=
    (hA.const_mul (1 / 2)).add (hB.const_mul (1 / 2))
  have hi : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i) :=
    (EuclideanSpace.proj i : 𝔼 6 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hj : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) j) :=
    (EuclideanSpace.proj j : 𝔼 6 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hfl : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => firstLength x (ξ : 𝔼 6)) := by
    unfold firstLength
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun l _ =>
      continuous_const.mul
        (((EuclideanSpace.proj l : 𝔼 6 →L[ℝ] ℝ).continuous.comp continuous_subtype_val).pow 2))
  refine hg.mono' ((hi.measurable.mul hj.measurable).div hfl.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hflnn : (0 : ℝ) ≤ firstLength x (ξ : 𝔼 6) := by rw [firstLength]; exact Real.sqrt_nonneg _
  have hAMGM : |(ξ : 𝔼 6) i| * |(ξ : 𝔼 6) j| ≤ ((ξ : 𝔼 6) i ^ 2 + (ξ : 𝔼 6) j ^ 2) / 2 := by
    nlinarith [sq_nonneg (|(ξ : 𝔼 6) i| - |(ξ : 𝔼 6) j|), sq_abs ((ξ : 𝔼 6) i),
      sq_abs ((ξ : 𝔼 6) j), abs_nonneg ((ξ : 𝔼 6) i), abs_nonneg ((ξ : 𝔼 6) j)]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hflnn]
  rcases eq_or_lt_of_le hflnn with hfl0 | hflpos
  · simp [← hfl0]
  · rw [div_le_iff₀ hflpos,
      show 1 / 2 * ((ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6))
            + 1 / 2 * ((ξ : 𝔼 6) j ^ 2 / firstLength x (ξ : 𝔼 6))
          = ((ξ : 𝔼 6) i ^ 2 + (ξ : 𝔼 6) j ^ 2) / 2 / firstLength x (ξ : 𝔼 6) from by ring,
      div_mul_cancel₀ _ (ne_of_gt hflpos)]
    exact hAMGM

end HarmonicMap
