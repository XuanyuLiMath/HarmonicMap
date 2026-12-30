module

public import HarmonicMap.SixSphere.SelfZonalCoeff
public import HarmonicMap.SixSphere.SelfZonalIBP
import HarmonicMap.SixSphere.SelfZonalDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two neighboring coefficients of a radial derivative

III.2D.3, `main.tex` lines 11662–11776. Integrate the product
of the field with a mode. The divergence term adds six to the
coefficient supplied by differentiating the polynomial.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- The coefficient of the weighted derivative depends only on the two
neighboring coefficients of the profile, also in degrees zero and one. -/
theorem self_zonal_by_parts (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) (j : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := selfZonalCoeff ν f
    selfZonalCoeff ν D j =
      ((j : ℝ) + 6) * selfZonalC j * F (j + 1) +
        (1 - (j : ℝ)) * selfZonalLower j * F (j - 1) := by
  intro ν F
  let b := (2 * (j : ℝ) + 5) * selfZonalLower j
  let L := fun t => b * selfZonal (j - 1) t - (j : ℝ) * t * selfZonal j t
  let G := fun t => L t * f t + selfZonal j t * D t
  have cp : ContinuousOn (selfZonal j) (Icc (-1) 1) := (self_zonal_continuous j).continuousOn
  have cl : Continuous L := (continuous_const.mul (self_zonal_continuous _)).sub
    ((continuous_const.mul continuous_id).mul (self_zonal_continuous _))
  have cg : ContinuousOn G (Icc (-1) 1) := (cl.continuousOn.mul hf).add (cp.mul hD)
  have c : ContinuousOn (fun t => selfZonal j t * f t) (Icc (-1) 1) := cp.mul hf
  have h (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun t => selfZonal j t * f t) (G t / (1 - t ^ 2)) t := by
    have hp : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    refine ((self_zonal_derivative j t hp.ne').mul (hd t ht)).congr_deriv ?_
    unfold G L b
    ring
  have hi := self_zonal_ibp a ha c cg h
  let d := (j : ℝ) + 6
  have iL : Integrable (fun t => b * (selfZonal (j - 1) t * f t)) ν :=
    (self_zonal_integrable a ha hf _).const_mul _
  have iR : Integrable (fun t => d * (selfZonal j t * (t * f t))) ν :=
    (self_zonal_integrable a ha (f := fun t => t * f t) (continuousOn_id.mul hf) j).const_mul _
  have iD : Integrable (fun t => selfZonal j t * D t) ν := self_zonal_integrable a ha hD j
  have iB : Integrable (fun t => selfZonal j t * D t + b * (selfZonal (j - 1) t * f t)) ν :=
    iD.add iL
  have hz : selfZonalCoeff ν D j + b * F (j - 1) -
      d * selfZonalCoeff ν (fun t => t * f t) j = 0 := by
    unfold F selfZonalCoeff
    rw [← integral_const_mul, ← integral_const_mul d, ← integral_add iD iL,
      ← integral_sub iB iR]
    refine Eq.trans ?_ hi
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [G, L, d]
    ring
  have hu : selfZonalCoeff ν (fun t => t * f t) j =
      selfZonalC j * F (j + 1) + selfZonalLower j * F (j - 1) := self_zonal_mul a ha hf j
  rw [hu] at hz
  unfold b d at hz
  linarith only [hz]

end HarmonicMap
