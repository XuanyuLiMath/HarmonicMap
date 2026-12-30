module

public import HarmonicMap.SixSphere.SelfZonalIBP
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radius moments for the weak radial estimate

III.4A.3, `main.tex` lines 13818–13837. Integrating the derivative
of the height times a radius power gives the mixed moment in (WR).
Subtracting this moment gives the recurrence for the radius alone.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Two consecutive moments of a fixed parity in the signed height law. -/
theorem self_wr_radius (a : 𝔼) (ha : ‖a‖ = 1) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let I := fun k : ℕ => ∫ t, r t ^ k ∂ν
    (∫ t, t ^ 2 * r t ^ j ∂ν) = I j / (7 + j) ∧
      I (j + 2) = (6 + j) / (7 + j) * I j := by
  intro ν r I
  let D := fun t : ℝ => (1 - ((j : ℝ) + 1) * t ^ 2) * r t ^ j
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have cf : Continuous (fun t => t * r t ^ j) := continuous_id.mul (cr.pow j)
  have cD : Continuous D :=
    (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).mul (cr.pow j)
  have hd (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun z => z * r z ^ j) (D t / (1 - t ^ 2)) t := by
    have hs : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    have ds : HasDerivAt (fun z => 1 - z ^ 2) (-(2 * t)) t := by
      simpa using ((hasDerivAt_id' t).pow 2).const_sub 1
    have dr : HasDerivAt r (-t / r t) t := by
      refine (ds.sqrt hs.ne').congr_deriv ?_
      unfold r
      ring
    have hr : r t ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hr₂ : r t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hs.le
    have de : -t / r t = -t * r t / (1 - t ^ 2) := by
      rw [← hr₂, sq, mul_div_mul_right _ _ hr]
    have dp : HasDerivAt (fun z => r z ^ j) (-(j : ℝ) * t * r t ^ j / (1 - t ^ 2)) t := by
      refine (dr.fun_pow j).congr_deriv ?_
      rw [de]
      cases j with
      | zero => simp
      | succ i => rw [Nat.succ_sub_one, pow_succ]; ring
    refine ((hasDerivAt_id' t).mul dp).congr_deriv ?_
    unfold D
    field_simp
    ring
  have hi := self_zonal_ibp a ha cf.continuousOn cD.continuousOn hd
  have ir : Integrable (fun t => r t ^ j) ν := self_pair_integrable a ha (cr.pow j).continuousOn
  have ix : Integrable (fun t => t ^ 2 * r t ^ j) ν :=
    self_pair_integrable a ha ((continuous_id.pow 2).mul (cr.pow j)).continuousOn
  have he : I j - (7 + (j : ℝ)) * (∫ t, t ^ 2 * r t ^ j ∂ν) = 0 := by
    unfold I
    rw [← integral_const_mul, ← integral_sub ir (ix.const_mul _)]
    refine Eq.trans ?_ hi
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [D]
    ring
  have hm : (∫ t, t ^ 2 * r t ^ j ∂ν) = I j / (7 + j) := by
    apply (eq_div_iff (by positivity : (7 : ℝ) + j ≠ 0)).mpr
    linarith only [he]
  refine ⟨hm, ?_⟩
  calc
    _ = I j - (∫ t, t ^ 2 * r t ^ j ∂ν) := by
      unfold I
      rw [← integral_sub ir ix]
      refine integral_congr_ae ?_
      filter_upwards [(self_angular_poles a ha).1] with t ht
      rw [pow_add, show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt ht.le]
      ring
    _ = _ := by rw [hm]; field_simp; ring

end HarmonicMap
