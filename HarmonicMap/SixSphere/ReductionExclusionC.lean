module

public import HarmonicMap.SixSphere.ReductionExclusionAB
public import HarmonicMap.SixSphere.ReductionRowsTwo

/-!
# The third row of constants

`main.tex` lines 1691–1833: the row with `β = 2/5` gives `z < .32` and `z e_* < .0036`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {D : SixHarmonics}

/-- Projection-cost bound for row C (`C = 0.09`): `𝒟 ≤ R₀ (.0283 z)`. -/
theorem rowC_projbound (hD : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    (reductionTest (2/5) 2 0.09 D).projectionCost ≤ D.R₀ * (0.0283 * D.z) := by
  obtain ⟨hz, _, he0, he13, -, -, -, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D hD hI
  obtain ⟨-, -, -, -, -, hDH, -, -, hDF, hD₀, -⟩ :=
    reductionTest_constants (2/5) 2 0.09 D (by norm_num)
  have hR0nn : (0 : ℝ) ≤ D.R₀ := by simp only [SixScalars.R₀]; linarith [he0]
  have hDHle : (reductionTest (2/5) 2 0.09 D).DH ≤ (reductionTest (2/5) 2 0.09 D).D₀ := by
    rw [hDH, hD₀]; nlinarith [hD.v_le]
  have h1' : ((reductionTest (2/5) 2 0.09 D).DH - (reductionTest (2/5) 2 0.09 D).D₀)
      * (1 - D.vStar) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hDHle]) (by linarith [hD.v_le])
  have h2' : (reductionTest (2/5) 2 0.09 D).DF
      - max (reductionTest (2/5) 2 0.09 D).D₀ (reductionTest (2/5) 2 0.09 D).DH ≤ 4.228 := by
    refine le_trans (sub_le_sub_left (le_max_left _ _) _) ?_
    rw [hDF, hD₀]; nlinarith [hD.v_le]
  have hc8 := projectionCost_le (K := reductionTest (2/5) 2 0.09 D) hD hz he0 he13.le
    (le_refl _) (by norm_num) h1' h2'
  refine le_trans hc8 (mul_le_mul_of_nonneg_left ?_ hR0nn)
  rw [show (reductionTest (2/5) 2 0.09 D).D = D from rfl, zero_div, zero_add]
  nlinarith [hz.le]

/-- The third row gives the final bounds `z < .32` and `z e_* < .0036`
(`main.tex` lines 1680-1684, 1828-1833). -/
theorem z_lt_and_mean_lt {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h12 : ∀ P : ComparisonParams, (Comparison.mk firstTest P (sixHarmonics u x)).Admissible →
      IsLinearBound u firstTest.r P.Df →
      (Comparison.mk firstTest P (sixHarmonics u x)).sum ≤ 0) :
    (sixScalars u x).z < 0.32 ∧ (sixScalars u x).z * (sixScalars u x).eStar < 0.0036 := by
  have hs : 0 < firstHarmonicMass u :=
    lt_trans (by norm_num) (show 0.759 < firstHarmonicMass u from h1.s_gt)
  have ht : 6 < linkEnergy u := by
    have h := show (0 : ℝ) < linkEnergy u - 6 from h1.t_pos; linarith
  have hD : (sixHarmonics u x).Coupled := coupled_sixHarmonics hu hF hs ht (h1.x_nonneg 0)
  obtain ⟨hz, _, he0, _, _, hwz, hd0, hsinv, -, -, -, -, -, -, -, hXC6⟩ := reduction_facts _ hD h1
  obtain ⟨hd2x, hz54s⟩ := spread_lt_and_z_lt hu hharm hF h1 h12
  have hd2h : spread (sixHarmonics u x).x < 0.20 := hd2x
  have hz54h : (sixHarmonics u x).z < 0.54 := hz54s
  change (sixHarmonics u x).z < 0.32 ∧ (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.0036
  -- `s ≥ .84`
  have hs84 : 0.84 ≤ (sixHarmonics u x).s := by
    have hsw : (sixHarmonics u x).s * (1 + (sixHarmonics u x).w) = 1 := by
      rw [← hsinv]; exact mul_one_div_cancel hD.s_pos.ne'
    nlinarith [hsw, hD.s_pos,
      mul_nonneg hD.s_pos.le (show (0 : ℝ) ≤ 0.19035 - (sixHarmonics u x).w from by
        nlinarith [hwz, hz54h])]
  -- `X ≤ 2.27`
  have hX227 : (sixHarmonics u x).x 0 ≤ 2.27 := by nlinarith [hXC6, hwz, hz54h]
  -- sum ≤ 0
  have hsumC := reductionTest_sum_nonpos hu hharm hF h1 h12 (β := 2/5) (σ := 2) (C := 0.09)
    (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num)
    ((inverseMomentConstant_table (x := (sixHarmonics u x).x) h1.x_nonneg h1.sum_x).2.2.1
      (by linarith [hd2h]) hs84)
  have hredC := rowTwo_ge hD h1 hX227 hz54h.le (by linarith [hd2h]) (rowC_projbound hD h1)
  have hredC0 : _ ≤ (0 : ℝ) := le_trans hredC (mul_nonpos_of_nonneg_of_nonpos hz.le hsumC)
  have hze : (0 : ℝ) ≤ (sixHarmonics u x).z * (sixHarmonics u x).eStar := mul_nonneg hz.le he0
  have hT := (reduced_gain_lower (sixHarmonics u x).x hd0).2.2 (by linarith [hd2h])
  exact ⟨reducedRowC_z_lt hd0 hz hz54h.le hze hT hredC0,
    reducedRowC_mean_lt hd0 hz54h.le hT hredC0⟩

end HarmonicMap
