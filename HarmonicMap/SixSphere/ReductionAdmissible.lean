module

public import HarmonicMap.SixSphere.ReductionVariance
public import HarmonicMap.SixSphere.CoupledScalars

/-!
# The comparison for the reduced tests

`main.tex` lines 1677–1724: the constants of the three rows satisfy the conditions of (E.12), so the
sum of the comparison is nonpositive.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {k : ℕ} {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- The reduced test with `β ∈ {3/10, 2/5}`, `σ > 0`, and an admissible inverse-moment
constant `C ≤ 0.17` has nonpositive comparison sum (`main.tex` lines 1677-1917). -/
theorem reductionTest_sum_nonpos (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (h1 : (sixScalars u x).InitialBounds)
    (h12 : ∀ P : ComparisonParams, (Comparison.mk firstTest P (sixHarmonics u x)).Admissible →
      IsLinearBound u firstTest.r P.Df →
      (Comparison.mk firstTest P (sixHarmonics u x)).sum ≤ 0)
    {β σ C : ℝ} (hβ : β = 3/10 ∨ β = 2/5) (hσ : 0 < σ) (hC : 0 < C) (hC' : C ≤ 0.17)
    (hI : IsInverseMomentConstant (firstHarmonicMass u) x C) :
    (reductionTest β σ C (sixHarmonics u x)).sum ≤ 0 := by
  have hβpos : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  have hs : 0 < firstHarmonicMass u :=
    lt_trans (by norm_num) (show 0.759 < firstHarmonicMass u from h1.s_gt)
  have ht : 6 < linkEnergy u := by
    have h := show (0 : ℝ) < linkEnergy u - 6 from h1.t_pos; linarith
  have hD := coupled_sixHarmonics hu hF hs ht (h1.x_nonneg 0)
  obtain ⟨hG, hL₀, hJ, hLc, hW, hDH, hDm, hAf, hDF, hD₀, hVc⟩ :=
    reductionTest_constants β σ C (sixHarmonics u x) hβpos
  have hadm : (reductionTest β σ C (sixHarmonics u x)).Admissible := by
    refine ⟨hβpos, (by norm_num : (0:ℝ) ≤ 1/10), (by norm_num : (1:ℝ)/10 < 1), hσ,
      mul_pos (by norm_num) hβpos, hI, ?_, ?_, ?_, ?_, ?_,
      mul_nonneg (by norm_num) hβpos.le, ?_, reductionTest_variance hu hharm hF h1 hβ⟩
    · rw [hL₀, hJ]; nlinarith [hβpos]
    · rw [hAf]; nlinarith [hβpos]
    · rw [hDH, hDF]; nlinarith [hβpos]
    · rw [hG]; nlinarith [hβpos]
    · -- `D₀ ≥ 0`
      rw [hD₀, sub_nonneg, le_div_iff₀ hC]
      have hbvc : β * (sixHarmonics u x).vStar * C ≤ β * 0.17 := by
        have h1' : β * (sixHarmonics u x).vStar ≤ β :=
          mul_le_of_le_one_right hβpos.le hD.v_le
        nlinarith [h1', hC', hC.le, mul_nonneg hβpos.le hD.v_nonneg]
      nlinarith [hbvc, hβpos]
    · rw [hDm]; show (reductionTest β σ C (sixHarmonics u x)).P.Dm' ≤ 9.15 * β
      rw [show (reductionTest β σ C (sixHarmonics u x)).P.Dm' = 5 * β from rfl]; nlinarith [hβpos]
  have hlin : IsLinearBound u firstTest.r (reductionTest β σ C (sixHarmonics u x)).P.Df := by
    change IsLinearBound u 7 85.75
    rw [show (85.75 : ℝ) = 12.25 * 7 from by norm_num]
    exact isLinearBound_trivial (by norm_num)
  exact h12 (reductionTest β σ C (sixHarmonics u x)).P hadm hlin

end HarmonicMap
