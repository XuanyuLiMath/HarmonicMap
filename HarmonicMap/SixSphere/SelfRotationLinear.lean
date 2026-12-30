module

public import HarmonicMap.SixSphere.CubicMoments
import HarmonicMap.Link.ArrayCurrent
import Mathlib.Tactic.Ring

/-!
# The linear and cubic pairing in the rotation comparison

In `main.tex` III.1.18–19, lines 8668–8688 and 8855–8866, identify
the ordered pairing in (NE) with the cubic entry in (LE). Keeping
both singular values as factors includes the case of a zero axis.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The ordered degree-one and degree-three pairing in singular frames. -/
theorem self_rotation_linear {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) (i h : Fin 7) :
    let P := fun (j : ℕ) k => harmonicProj 6 j (fun ξ => ⟪u ξ, f k⟫)
    α h * ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 1 i)), P 3 h⟫ =
      α i * cubicEntry u e h i := by
  intro P
  have hp (j : ℕ) (k : Fin 7) :
      ⇑(P j k) =ᵐ[sphereMeasure 𝔼] fun ξ => ⟪harmonicPart u j ξ, f k⟫ := by
    unfold P
    rw [harmonicProj_inner_const j hu.contDiffOn]
    exact eta_ae j (f k)
  rw [inner_eq_integral_of_aeeq _ _ (coeFn_sphereMul 6 (e h) _) (hp 3 h),
    cubicEntry, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [coeFn_sphereMul 6 (e i) (P 1 i), hp 1 i, harmonicPart_one_ae hu.contDiffOn]
    with ξ hmul hproj hlin
  rw [hmul, hproj, hlin, ← ContinuousLinearMap.adjoint_inner_right, hA' i, hA h,
    real_inner_smul_right, real_inner_smul_right]
  ring

end HarmonicMap
