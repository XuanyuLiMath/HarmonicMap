module

public import HarmonicMap.SixSphere.ReductionAdmissible
public import HarmonicMap.SixSphere.ReductionRowsOne

/-!
# The first two rows of constants

`main.tex` lines 1691–1833: the rows with `β = 3/10` give `d < .20` and `z < .54`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {D : SixHarmonics}

/-- Projection-cost bound for row A (`C = 0.17`): `𝒟 ≤ R₀ (.0337 + .0278 z)`. -/
theorem rowA_projbound (hD : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    (reductionTest (3/10) 3 0.17 D).projectionCost ≤ D.R₀ * (0.0337 + 0.0278 * D.z) := by
  obtain ⟨hz, _, he0, he13, -, -, -, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D hD hI
  obtain ⟨-, -, -, -, -, hDH, -, -, hDF, hD₀, -⟩ :=
    reductionTest_constants (3/10) 3 0.17 D (by norm_num)
  have hR0nn : (0 : ℝ) ≤ D.R₀ := by simp only [SixScalars.R₀]; linarith [he0]
  have h1' : ((reductionTest (3/10) 3 0.17 D).DH - (reductionTest (3/10) 3 0.17 D).D₀)
      * (1 - D.vStar) ≤ 0.46 := by
    rw [hDH, hD₀]; nlinarith [sq_nonneg (D.vStar - 0.411), hD.v_nonneg, hD.v_le]
  have h2' : (reductionTest (3/10) 3 0.17 D).DF
      - max (reductionTest (3/10) 3 0.17 D).D₀ (reductionTest (3/10) 3 0.17 D).DH ≤ 4.1632 := by
    refine le_trans (sub_le_sub_left (le_max_right _ _) _) ?_
    rw [hDF, hDH]; norm_num
  have hc8 := projectionCost_le (K := reductionTest (3/10) 3 0.17 D) hD hz he0 he13.le
    (by norm_num) (by norm_num) h1' h2'
  refine le_trans hc8 (mul_le_mul_of_nonneg_left ?_ hR0nn)
  rw [show (reductionTest (3/10) 3 0.17 D).D = D from rfl]
  have hsbound : (0.46 : ℝ) / (18 * D.s) ≤ 0.0337 := by
    rw [div_le_iff₀ (by linarith [hD.s_pos] : (0 : ℝ) < 18 * D.s)]; nlinarith [hI.s_gt]
  nlinarith [hsbound, hz.le]

/-- Projection-cost bound for row B (`C = 0.10`): `𝒟 ≤ R₀ (.0196 z)`. -/
theorem rowB_projbound (hD : D.Coupled) (hI : D.toSixScalars.InitialBounds) :
    (reductionTest (3/10) 3 0.10 D).projectionCost ≤ D.R₀ * (0.0196 * D.z) := by
  obtain ⟨hz, _, he0, he13, -, -, -, -, -, -, -, -, -, -, -, -⟩ := reduction_facts D hD hI
  obtain ⟨-, -, -, -, -, hDH, -, -, hDF, hD₀, -⟩ :=
    reductionTest_constants (3/10) 3 0.10 D (by norm_num)
  have hR0nn : (0 : ℝ) ≤ D.R₀ := by simp only [SixScalars.R₀]; linarith [he0]
  have hDHle : (reductionTest (3/10) 3 0.10 D).DH ≤ (reductionTest (3/10) 3 0.10 D).D₀ := by
    rw [hDH, hD₀]; nlinarith [hD.v_le]
  have h1' : ((reductionTest (3/10) 3 0.10 D).DH - (reductionTest (3/10) 3 0.10 D).D₀)
      * (1 - D.vStar) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hDHle]) (by linarith [hD.v_le])
  have h2' : (reductionTest (3/10) 3 0.10 D).DF
      - max (reductionTest (3/10) 3 0.10 D).D₀ (reductionTest (3/10) 3 0.10 D).DH ≤ 2.9247 := by
    refine le_trans (sub_le_sub_left (le_max_left _ _) _) ?_
    rw [hDF, hD₀]; nlinarith [hD.v_le]
  have hc8 := projectionCost_le (K := reductionTest (3/10) 3 0.10 D) hD hz he0 he13.le
    (le_refl _) (by norm_num) h1' h2'
  refine le_trans hc8 (mul_le_mul_of_nonneg_left ?_ hR0nn)
  rw [show (reductionTest (3/10) 3 0.10 D).D = D from rfl, zero_div, zero_add]
  nlinarith [hz.le]

/-- The first two rows exclude the large-spread and large-energy regimes,
giving the bounds `d < .20`, `z < .54` (`main.tex` lines 1680-1684). -/
theorem spread_lt_and_z_lt {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h12 : ∀ P : ComparisonParams, (Comparison.mk firstTest P (sixHarmonics u x)).Admissible →
      IsLinearBound u firstTest.r P.Df →
      (Comparison.mk firstTest P (sixHarmonics u x)).sum ≤ 0) :
    spread x < 0.20 ∧ (sixScalars u x).z < 0.54 := by
  have hs : 0 < firstHarmonicMass u :=
    lt_trans (by norm_num) (show 0.759 < firstHarmonicMass u from h1.s_gt)
  have ht : 6 < linkEnergy u := by
    have h := show (0 : ℝ) < linkEnergy u - 6 from h1.t_pos; linarith
  have hD : (sixHarmonics u x).Coupled := coupled_sixHarmonics hu hF hs ht (h1.x_nonneg 0)
  obtain ⟨hz, hz16, -, -, -, hwz, hd0, hsinv, -, -, -, -, -, -, -, -⟩ := reduction_facts _ hD h1
  change spread (sixHarmonics u x).x < 0.20 ∧ (sixHarmonics u x).z < 0.54
  have hXle : ∀ i, (sixHarmonics u x).x i ≤ 2.6 := fun i => le_trans (hF.antitone (Fin.zero_le i))
    (show x 0 ≤ 2.6 from h1.X_lt.le)
  have hsg : 0 ≤ spreadGain (sixHarmonics u x).x := by
    rw [spreadGain]; exact div_nonneg (by nlinarith [hd0]) (by nlinarith [hd0])
  have hTnn : (0 : ℝ) ≤ 0.308 * spreadGain (sixHarmonics u x).x * spread (sixHarmonics u x).x :=
    mul_nonneg (mul_nonneg (by norm_num) hsg) hd0
  -- Row A
  have hsumA := reductionTest_sum_nonpos hu hharm hF h1 h12 (β := 3/10) (σ := 3) (C := 0.17)
    (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
    ((inverseMomentConstant_table (x := (sixHarmonics u x).x) h1.x_nonneg h1.sum_x).1
      hXle h1.spread_lt.le h1.s_gt.le)
  obtain ⟨EA, hEA, hredA⟩ := rowOne_ge (C := 0.17) (P := 0.0337 + 0.0278 * (sixHarmonics u x).z)
    hD h1 (by positivity) (by nlinarith [hz16]) (rowA_projbound hD h1)
  have hredA0 : _ ≤ (0 : ℝ) := le_trans hredA (mul_nonpos_of_nonneg_of_nonpos hz.le hsumA)
  have hd4 : spread (sixHarmonics u x).x < 0.4 := by
    by_contra hcon; rw [not_lt] at hcon
    have hT := (reduced_gain_lower (sixHarmonics u x).x hd0).1 hcon
    linarith [reducedRowA_pos_spread hz hcon h1.spread_lt.le hT hEA, hredA0]
  have hz72 : (sixHarmonics u x).z < 0.72 := by
    by_contra hcon; rw [not_lt] at hcon
    linarith [reducedRowA_pos_energy hcon hz16.le hd0 hd4.le hTnn hEA, hredA0]
  -- `s ≥ .797`
  have hs797 : 0.797 ≤ (sixHarmonics u x).s := by
    have hwle : (sixHarmonics u x).w ≤ 0.2538 := le_trans hwz (by nlinarith [hz72])
    have hsw : (sixHarmonics u x).s * (1 + (sixHarmonics u x).w) = 1 := by
      rw [← hsinv]; exact mul_one_div_cancel hD.s_pos.ne'
    nlinarith [hsw, hD.s_pos,
      mul_nonneg hD.s_pos.le (show (0 : ℝ) ≤ 0.2538 - (sixHarmonics u x).w from by linarith [hwle])]
  -- Row B
  have hsumB := reductionTest_sum_nonpos hu hharm hF h1 h12 (β := 3/10) (σ := 3) (C := 0.10)
    (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
    ((inverseMomentConstant_table (x := (sixHarmonics u x).x) h1.x_nonneg h1.sum_x).2.1
      (by linarith [hd4]) hs797)
  obtain ⟨EB, hEB, hredB⟩ := rowOne_ge (C := 0.10) (P := 0.0196 * (sixHarmonics u x).z)
    hD h1 (by positivity) (by nlinarith [hz16]) (rowB_projbound hD h1)
  have hredB0 : _ ≤ (0 : ℝ) := le_trans hredB (mul_nonpos_of_nonneg_of_nonpos hz.le hsumB)
  have hd2 : spread (sixHarmonics u x).x < 0.2 := by
    by_contra hcon; rw [not_lt] at hcon
    have hT := (reduced_gain_lower (sixHarmonics u x).x hd0).2.1 hcon
    linarith [reducedRowB_pos_spread hz hcon hd4.le hT hEB, hredB0]
  have hz54 : (sixHarmonics u x).z < 0.54 := by
    by_contra hcon; rw [not_lt] at hcon
    linarith [reducedRowB_pos_energy hcon hz72.le hd0 hd2.le hTnn hEB, hredB0]
  exact ⟨by linarith [hd2], hz54⟩

end HarmonicMap
