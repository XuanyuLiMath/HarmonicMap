module

public import HarmonicMap.Defs.SelfWRMoment
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Error of the affine test in the strong current estimate

III.5C.3 of `main.tex`. The two residual coefficients are
polynomials in the radius. Their three products have integrals
affine in the mean radius after division by s.
-/

@[expose] public section

namespace HarmonicMap

/-- Coefficient of b in the difference between the source and the affine test. -/
noncomputable def selfSCB (r : ℝ) : ℝ :=
  (-31.12875) + 51.8925 * r - 12.9538125 * r ^ 2 - 4.7175 * r ^ 3 +
    1.518525 * r ^ 4 + 0.0677875 * r ^ 6

/-- Coefficient of v in the same difference. -/
noncomputable def selfSCV (r : ℝ) : ℝ :=
  115.4 - 298.03125 * r + 149.05125 * r ^ 2 + 27.09375 * r ^ 3 -
    1.0795 * r ^ 4 - 0.04675 * r ^ 6

/-- The b diagonal of the integrated squared error, before division by 24. -/
noncomputable def selfSCBB (M : ℝ) : ℝ :=
  41686131362181209 / 9609600000000 - 24007222505907 / 5120000000 * M

/-- The off-diagonal of the integrated squared error, before division by 24. -/
noncomputable def selfSCBV (M : ℝ) : ℝ :=
  (-4013178606104347 / 160160000000) + 111325515309819 / 4096000000 * M

/-- The v diagonal of the integrated squared error, before division by 24. -/
noncomputable def selfSCVV (M : ℝ) : ℝ :=
  178829349004587 / 1232000000 - 3226197279843 / 20480000 * M

end HarmonicMap
