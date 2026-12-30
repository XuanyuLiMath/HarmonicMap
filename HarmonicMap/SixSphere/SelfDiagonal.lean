module

public import HarmonicMap.SixSphere.SelfDiagonalTrace
public import HarmonicMap.SixSphere.SelfDiagonalCurrent
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import HarmonicMap.SixSphere.ExteriorIdentities
public import HarmonicMap.SixSphere.DegreeCoupling

/-!
# The squares of the singular values

III.1.5 of `main.tex`. In the matched frames the square of each singular value of the first harmonic
is its mass times the normalized axis. No division by a singular value occurs.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α z x : Fin 7 → ℝ}

/-- The squared singular values in matched bases are `s x_i`. -/
theorem self_axis_sq (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (i : Fin 7) :
    α i ^ 2 = firstHarmonicMass u * x i := by
  have h := hF.inner_firstHarmonic i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hA, norm_smul, f.norm_eq_one,
    mul_one, Real.norm_eq_abs, sq_abs] at h
  exact h

end HarmonicMap
