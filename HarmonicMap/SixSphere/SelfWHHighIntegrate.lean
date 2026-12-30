module

public import HarmonicMap.SixSphere.SelfWHHighLink

/-!
# Integrating the two high interactions

III.4E.2 of `main.tex`. Sum the two costs before using
the upper bound of the strong and weak forms.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

/-- Integrated (AW3) with the first line of (4C.5). -/
theorem self_wh_high_integrate {ν : Measure ℝ} {T K H X Y W S Z U : ℝ → ℝ}
    (it : Integrable T ν) (ik : Integrable K ν) (ih : Integrable H ν)
    (ix : Integrable X ν) (iy : Integrable Y ν) (iw : Integrable W ν)
    (is : Integrable S ν) (iz : Integrable Z ν) (iu : Integrable U ν)
    (h : ∀ᵐ z ∂ν, |T z| + |K z| + 15.15 * H z +
      (16.85 * X z + 27.5 * Y z + 45 * W z) ≤ S z + Z z + 82 * X z + U z) :
    |∫ z, T z ∂ν| + |∫ z, K z ∂ν| + 15.15 * (∫ z, H z ∂ν) +
      (16.85 * (∫ z, X z ∂ν) + 27.5 * (∫ z, Y z ∂ν) + 45 * (∫ z, W z ∂ν)) ≤
      (∫ z, S z ∂ν) + (∫ z, Z z ∂ν) + 82 * (∫ z, X z ∂ν) + ∫ z, U z ∂ν := by
  have ia : Integrable (fun z => |T z| + |K z|) ν := it.abs.add ik.abs
  have ib : Integrable (fun z => |T z| + |K z| + 15.15 * H z) ν := ia.add (ih.const_mul _)
  have ic : Integrable (fun z => 16.85 * X z + 27.5 * Y z) ν :=
    (ix.const_mul _).add (iy.const_mul _)
  have id' : Integrable (fun z => 16.85 * X z + 27.5 * Y z + 45 * W z) ν :=
    ic.add (iw.const_mul _)
  have ie : Integrable (fun z => S z + Z z) ν := is.add iz
  have iff' : Integrable (fun z => S z + Z z + 82 * X z) ν := ie.add (ix.const_mul _)
  have h' : (∫ z, |T z| + |K z| + 15.15 * H z +
      (16.85 * X z + 27.5 * Y z + 45 * W z) ∂ν) ≤
      ∫ z, S z + Z z + 82 * X z + U z ∂ν :=
    integral_mono_ae (ib.add id') (iff'.add iu) h
  rw [integral_add ib id', integral_add ia (ih.const_mul _), integral_add it.abs ik.abs,
    integral_add ic (iw.const_mul _), integral_add (ix.const_mul _) (iy.const_mul _),
    integral_add iff' iu, integral_add ie (ix.const_mul _), integral_add is iz] at h'
  simp only [integral_const_mul] at h'
  exact le_trans (add_le_add_left (add_le_add_left
    (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs) _) _) h'

end HarmonicMap
