module

public import P2.Work_D13

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- **D13.** The second (E.ID) estimate: `‖V · p‖² ≤ C (ℐ + 18 ℱ)`. -/
theorem even_contraction_defect_bound (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35)
    {C : ℝ} (hC : IsInverseMomentConstant (firstHarmonicMass u) x C) :
    evenContractionMass u ≤ C * (angularDefect u x + 18 * cubicTail u) := by
  obtain ⟨hxnn, hsum7, -, -, -⟩ := frame_facts hF hs
  obtain ⟨hp0, hp1, hp2⟩ := axis_pos_of_spread_le hxnn hsum7 hF.antitone hd
  have hC0 : 0 ≤ C := by
    obtain ⟨_, _, _, hcinv, _, _, hcC, _, _⟩ := hC; exact le_trans hcinv hcC
  have hInn : 0 ≤ angularDefect u x := (angularDefect_eq hF hs hd).2
  have hFnn : 0 ≤ cubicTail u := by
    rw [show cubicTail u = ∫ ξ, ‖weightedOdd u (ξ : 𝔼 6)
          - firstHarmonic (weightedOdd u) (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) from
      (integral_normSq_sub_firstHarmonic (continuous_weightedOdd hu)).symm]
    exact integral_nonneg fun ξ => sq_nonneg _
  have hdefnn : 0 ≤ angularDefect u x + 18 * cubicTail u :=
    add_nonneg hInn (mul_nonneg (by norm_num) hFnn)
  have ha2 := (lengthWeight_bounds hxnn hp0 hp1 hp2 hsum7 hs.le).2
  have ha2pos : 0 < lengthWeight (firstHarmonicMass u) x ^ 2 := lt_of_lt_of_le hs ha2
  have hint := even_contraction_integral_bound hu (lengthWeight (firstHarmonicMass u) x)
  have hD12 := inverse_defect_bound hu hF hs hd hC
  have h2 : firstHarmonicMass u * C * (angularDefect u x + 18 * cubicTail u)
      ≤ lengthWeight (firstHarmonicMass u) x ^ 2 * (C * (angularDefect u x + 18 * cubicTail u)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right ha2 (mul_nonneg hC0 hdefnn)
  exact le_of_mul_le_mul_left (le_trans (le_trans hint hD12) h2) ha2pos

end HarmonicMap
