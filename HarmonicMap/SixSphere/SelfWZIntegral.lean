module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating the diagonal comparison

III.4G.4 of `main.tex`. Keep the two sides of the estimate in a form
that cancels the centered angular energy.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- The integrated lower bound with all summands separated. -/
theorem self_wz_integral {ν : Measure ℝ} {T E H D R L P J F G : ℝ → ℝ}
    (it : Integrable T ν) (ie : Integrable E ν) (ih : Integrable H ν) (id' : Integrable D ν)
    (ir : Integrable R ν) (il : Integrable L ν) (ip : Integrable P ν) (ij : Integrable J ν)
    (iF : Integrable F ν) (iG : Integrable G ν)
    (h : ∀ᵐ z ∂ν, T z + E z - H z + D z ≤ R z - L z - P z + J z + F z + G z) :
    (∫ z, T z ∂ν) + (∫ z, E z ∂ν) - (∫ z, H z ∂ν) + (∫ z, D z ∂ν) ≤
    (∫ z, R z ∂ν) - (∫ z, L z ∂ν) - (∫ z, P z ∂ν) + (∫ z, J z ∂ν) +
      (∫ z, F z ∂ν) + ∫ z, G z ∂ν := by
  have ia : Integrable (fun z => T z + E z) ν := it.add ie
  have ib : Integrable (fun z => T z + E z - H z) ν := ia.sub ih
  have ic : Integrable (fun z => R z - L z) ν := ir.sub il
  have ix : Integrable (fun z => R z - L z - P z) ν := ic.sub ip
  have iy : Integrable (fun z => R z - L z - P z + J z) ν := ix.add ij
  have iz : Integrable (fun z => R z - L z - P z + J z + F z) ν := iy.add iF
  rw [← integral_add it ie, ← integral_sub ia ih, ← integral_add ib id', ← integral_sub ir il,
    ← integral_sub ic ip, ← integral_add ix ij, ← integral_add iy iF, ← integral_add iz iG]
  exact integral_mono_ae (ib.add id') (iz.add iG) h

end HarmonicMap
