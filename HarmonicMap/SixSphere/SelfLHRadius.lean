module

public import HarmonicMap.SixSphere.SelfAdjacentRadial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial energy after multiplication by the radius

III.6B.1 of `main.tex`, (EV3). The signed height law gives zero mass
to the poles. After cancelling the squared radius, apply the radial
divergence identity to the square of the original profile.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weighted derivative of the radius times a profile and its Dirichlet integral. -/
theorem self_lh_radius (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt F (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let G := fun t => r t * F t
    let X := fun t => r t * (D t - t * F t)
    (∀ t ∈ Ioo (-1) 1, HasDerivAt G (X t / (1 - t ^ 2)) t) ∧
      (∫ t, X t ^ 2 / (1 - t ^ 2) ∂ν) = ∫ t, D t ^ 2 + (1 - 6 * t ^ 2) * F t ^ 2 ∂ν := by
  intro ν r G X
  constructor
  · intro t ht
    have hs : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    have dr : HasDerivAt r (-t * r t / (1 - t ^ 2)) t := by
      have ds : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub 1
      have hr := (Real.sqrt_pos.mpr hs).ne'
      refine (ds.sqrt hs.ne').congr_deriv ?_
      unfold r
      field_simp
      rw [Real.sq_sqrt hs.le]
    refine (dr.mul (hd t ht)).congr_deriv ?_
    unfold X
    ring
  · have he : (∫ t, X t ^ 2 / (1 - t ^ 2) ∂ν) = ∫ t, (D t - t * F t) ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [(self_angular_poles a ha).1] with t ht
      unfold X r
      rw [mul_pow, Real.sq_sqrt ht.le, mul_div_cancel_left₀ _ ht.ne']
    let f := fun t => F t ^ 2
    let g := fun t => 2 * F t * D t
    have cg : ContinuousOn g (Icc (-1) 1) := by unfold g; fun_prop
    have df (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt f (g t / (1 - t ^ 2)) t := by
      refine ((hd t ht).pow 2).congr_deriv ?_
      simp only [g, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    have hi : Integrable (fun t => (D t - t * F t) ^ 2) ν :=
      self_pair_integrable a ha (by fun_prop)
    have hj : Integrable (fun t => D t ^ 2 + (1 - 6 * t ^ 2) * F t ^ 2) ν :=
      self_pair_integrable a ha (by fun_prop)
    rw [he, eq_comm, ← sub_eq_zero, ← integral_sub hj hi]
    refine Eq.trans ?_ (self_adjacent_radial a ha (f := f) (hf.pow 2) cg df 1 0).2
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [f, g]
    ring

end HarmonicMap
