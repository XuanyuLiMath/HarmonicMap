module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Combining the angular and radial parts of the comparison

III.4E.1 of `main.tex`. Keep the first three modes together
in a single integral. Only the degree-two radial energy is
used here.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- Exchange the two angular sums and add the integrated odd reserve once. -/
theorem self_wj_balance {ν : Measure ℝ} {U T : ℕ → ℝ → ℝ} {F E C O D : ℝ → ℝ}
    (hF : Integrable F ν) (hE : Integrable E ν) (hC : Integrable C ν)
    (hU : Integrable (fun z => ∑' n, U n z) ν)
    (sU : HasSum (fun n => ∫ z, U n z ∂ν) (∫ z, ∑' n, U n z ∂ν))
    (sT : HasSum (fun n => ∫ z, T n z ∂ν) (∫ z, E z ∂ν))
    (hu : ∀ᵐ z ∂ν, F z + (∑' n, U n z) ≤ E z + C z)
    (hd : 36 * (∫ z, O z ∂ν) ≤ ∫ z, D z ∂ν) :
    (∫ z, F z ∂ν) + (∑' n, ∫ z, U n z ∂ν) + 36 * (∫ z, O z ∂ν) ≤
      (∑' n, ∫ z, T n z ∂ν) + (∫ z, C z ∂ν) + ∫ z, D z ∂ν := by
  rw [sU.tsum_eq, sT.tsum_eq, ← integral_add hF hU, ← integral_add hE hC]
  exact add_le_add (integral_mono_ae (hF.add hU) (hE.add hC) hu) hd

end HarmonicMap
