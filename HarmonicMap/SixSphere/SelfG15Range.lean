module

public import HarmonicMap.Defs.SixSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The ranges for the second localized comparison

III.1.23, `main.tex` lines 9544–9551. Recover the new bounds on w,
the first mass and the mean correction directly on the frame from (G14).
-/

public section

namespace HarmonicMap

/-- The scalar improvements from the upper bound on z. -/
theorem self_g_fifteen_range {D : SixScalars} (hs : 0 < D.s) (ht : 0 < D.t)
    (hz : D.z < 0.388) (hp : D.z * D.eStar < 0.010)
    (hw : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar)) :
    D.w < 0.066 ∧ 0.938 < D.s ∧ D.Z₀ < 0.448 := by
  have hw' : D.w < 0.066 := by linarith only [hz, hp, hw]
  have hZ : D.Z₀ = D.z + 6 * (D.z * D.eStar) := by
    unfold SixScalars.Z₀ SixScalars.z SixScalars.eStar
    field_simp
  refine ⟨hw', ?_, by linarith only [hZ, hz, hp]⟩
  unfold SixScalars.w at hw'
  rw [div_lt_iff₀ hs] at hw'
  linarith only [hw']

end HarmonicMap
