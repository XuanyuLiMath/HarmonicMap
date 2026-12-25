module

public import HarmonicMap.SixSphere.ReductionExclusionC

/-!
# II.4: the first three reductions

`main.tex` lines 1677–1917. Consumes (E.1), (E.12) for the test (E.10), II.B.1 and II.C.
The bounds (E.1) and the comparison (E.12) imply the reduced bounds (E.13).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

set_option linter.unusedVariables false in
/-- **Chapter II.4.** The bounds (E.1) and the comparison (E.12) for the test (E.10), used with the
three rows of constants of lines 1691–1698, imply the bounds (E.13). -/
theorem reducedBounds_of_comparison {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h12 : ∀ P : ComparisonParams, (Comparison.mk firstTest P (sixHarmonics u x)).Admissible →
      IsLinearBound u firstTest.r P.Df →
      (Comparison.mk firstTest P (sixHarmonics u x)).sum ≤ 0) :
    (sixScalars u x).ReducedBounds := by
  have hs : 0 < firstHarmonicMass u :=
    lt_trans (by norm_num) (show 0.759 < firstHarmonicMass u from h1.s_gt)
  have ht : 6 < linkEnergy u := by
    have h := show (0 : ℝ) < linkEnergy u - 6 from h1.t_pos; linarith
  have hD : (sixHarmonics u x).Coupled :=
    coupled_sixHarmonics hu.toIsSmoothLink hF hs ht (h1.x_nonneg 0)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hXC6⟩ := reduction_facts _ hD h1
  obtain ⟨hdA, -⟩ := spread_lt_and_z_lt hu.toIsSmoothLink hu.harmonic hF h1 h12
  obtain ⟨hzC, hmeanC⟩ := z_lt_and_mean_lt hu.toIsSmoothLink hu.harmonic hF h1 h12
  have hzCh : (sixHarmonics u x).z < 0.32 := hzC
  have hmeanCh : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.0036 := hmeanC
  have hwlt : (sixHarmonics u x).w < 0.0463 := by nlinarith [hD.w_le, hzCh, hmeanCh]
  have hXlt : (sixHarmonics u x).x 0 < 1.95 := by nlinarith [hXC6, hwlt, hzCh]
  refine ⟨hzC, hdA, ?_, hwlt, hXlt⟩
  have hBS : (sixScalars u x).z * (sixScalars u x).eStar
      = (sixScalars u x).B / (sixScalars u x).s := by
    rw [SixScalars.z, SixScalars.eStar, div_mul_div_comm, mul_comm (sixScalars u x).s,
      mul_div_mul_left _ _ (ne_of_gt h1.t_pos)]
  rw [← hBS]; exact hmeanC

end HarmonicMap
