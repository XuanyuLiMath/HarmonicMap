module

public import HarmonicMap.SixSphere.SelfTrialAxial
import Mathlib.Tactic.Ring

/-!
# The constant rotation paired with the axial derivative

III.2B.1, `main.tex` lines 10934–10942. Test the constant rotation current
against the rank-one linear map given by the height and the last target vector.
-/

open Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- The last column of the constant target rotation has zero axial pairing. -/
theorem self_strong_current {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b j : 𝔼) :
    shiftedJacobiBilin (hShift 6) u (arrayColumn (d := 6) u (fun _ => j) 0 b)
      (conformalField u a) = 0 := by
  let L := (innerSL ℝ a).smulRight b
  let e := EuclideanSpace.basisFun (Fin 7) ℝ
  have hj : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 => j) {0}ᶜ := contDiffOn_const
  refine (self_trial_axial_pair hu hharm a b hj).trans (mul_eq_zero_of_right _ ?_)
  refine Eq.trans ?_ (integral_currentPairing_const hu hharm j L)
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have h (v : 𝔼) : (∑ i, ⟪a, e i⟫ * ⟪conformalField u (e i) ξ, v⟫) =
      ⟪conformalField u a ξ, v⟫ := by
    have he := congrArg (fun y => (⟪fderiv ℝ (homExt u) ξ y, v⟫ : ℝ)) (e.sum_repr' a)
    simpa only [map_sum, map_smul, sum_inner, real_inner_smul_left, real_inner_comm a,
      conformalField] using he
  beta_reduce
  rw [currentPairing_eq_sum_basis u _ L e, ← h b, ← h j, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [L, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_right]
  ring

end HarmonicMap
