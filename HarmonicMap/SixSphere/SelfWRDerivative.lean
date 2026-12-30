module

public import HarmonicMap.Defs.SelfWR
public import HarmonicMap.SixSphere.SelfZonalCoeff
public import HarmonicMap.SixSphere.SelfZonalIBP
import HarmonicMap.SixSphere.SelfWRODE
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairing a radial derivative with a zonal mode

III.4A.1, `main.tex` lines 13682–13706. Integrate the product of the
radial profile and the derivative of the zonal polynomial. The drift
in the zonal equation cancels the divergence of the signed height law.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The radial Dirichlet pairing with a zonal mode is its eigenvalue times the coefficient. -/
theorem self_wr_derivative (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, D t * deriv (selfZonal j) t ∂ν) = selfWRLambda j * selfZonalCoeff ν f j := by
  intro ν
  let p := deriv (selfZonal j)
  let G := fun t => D t * p t + f t * (6 * t * p t - selfWRLambda j * selfZonal j t)
  have cp : ContinuousOn p (Icc (-1) 1) :=
    ((self_wr_smooth j).continuous_deriv (by simp)).continuousOn
  have cg : ContinuousOn G (Icc (-1) 1) :=
    (hD.mul cp).add (hf.mul (((continuousOn_const.mul continuousOn_id).mul cp).sub
      (continuousOn_const.mul (self_zonal_continuous j).continuousOn)))
  have h (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun t => f t * p t) (G t / (1 - t ^ 2)) t := by
    have hp : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    refine ((hd t ht).mul (self_wr_ode j t hp.ne')).congr_deriv ?_
    unfold G p
    ring
  have hi := self_zonal_ibp a ha (hf.mul cp) cg h
  have iD : Integrable (fun t => D t * deriv (selfZonal j) t) ν :=
    self_pair_integrable a ha (hD.mul cp)
  have iF : Integrable (fun t => selfWRLambda j * (selfZonal j t * f t)) ν :=
    (self_zonal_integrable a ha hf j).const_mul _
  apply sub_eq_zero.mp
  unfold selfZonalCoeff
  rw [← integral_const_mul, ← integral_sub iD iF]
  refine Eq.trans ?_ hi
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [G, p, Pi.mul_apply]
  ring

end HarmonicMap
