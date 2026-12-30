module

public import HarmonicMap.SixSphere.SelfWDWeightedIntegral
import Mathlib.Tactic.Ring

/-!
# Separation of the weak round contributions

III.2A.1 and III.4E.3 of `main.tex`. Only the two costs at angular
degree one and the weak terms of the cylindrical forms remain
after removing the contribution from (RE11).
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

/-- Split the integrated right side of the estimate in III.4E.4. -/
theorem self_cyl_strip {ν : Measure ℝ} (s : ℝ) {A B C D E F G K L : ℝ → ℝ}
    (ha : Integrable A ν) (hb : Integrable B ν) (hc : Integrable C ν)
    (hd : Integrable D ν) (he : Integrable E ν) (hf : Integrable F ν)
    (hg : Integrable G ν) (hk : Integrable K ν) (hl : Integrable L ν) :
    let U := fun z => A z + B z + 36 * C z + s * (D z + E z) +
      (16.85 + 36 * s) * F z + (16.85 + 14 * s) * G z
    let H := fun z => (27.5 + 34 * s) * K z + (45 + 34 * s) * L z
    (∫ z, U z ∂ν) + (∫ z, H z ∂ν) =
      (∫ z, A z ∂ν) + (∫ z, B z ∂ν) + 36 * (∫ z, C z ∂ν) +
        (16.85 * ((∫ z, F z ∂ν) + ∫ z, G z ∂ν) + 27.5 * (∫ z, K z ∂ν) +
          45 * (∫ z, L z ∂ν)) +
        (s * ((∫ z, D z ∂ν) + ∫ z, E z ∂ν) + 36 * s * (∫ z, F z ∂ν) +
          14 * s * (∫ z, G z ∂ν) + 34 * s * ((∫ z, K z ∂ν) + ∫ z, L z ∂ν)) := by
  intro U H
  have hi : Integrable (fun z => A z + B z + 36 * C z) ν :=
    (ha.add hb).add (hc.const_mul _)
  have hj : Integrable (fun z => s * (D z + E z)) ν := (hd.add he).const_mul _
  have hp : Integrable (fun z => A z + B z + 36 * C z + s * (D z + E z)) ν := hi.add hj
  have hq : Integrable (fun z => A z + B z + 36 * C z + s * (D z + E z) +
      (16.85 + 36 * s) * F z) ν := hp.add (hf.const_mul _)
  have hab : Integrable (fun z => A z + B z) ν := ha.add hb
  unfold U H
  rw [integral_add hq (hg.const_mul _), integral_add hp (hf.const_mul _),
    integral_add hi hj, integral_add hab (hc.const_mul _), integral_add ha hb,
    integral_add (hk.const_mul _) (hl.const_mul _)]
  simp only [integral_const_mul, integral_add hd he]
  ring

end HarmonicMap
