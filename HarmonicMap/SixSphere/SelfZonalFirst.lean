module

public import HarmonicMap.SixSphere.SelfZonalParseval
public import HarmonicMap.SixSphere.SelfZonalFactor
public import HarmonicMap.SixSphere.SelfZonalSquare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first expansion of the radial derivative

III.2D.3, `main.tex` lines 11662–11708, (2D.4). The mass expansion
pairs adjacent entries in the two coefficient sequences. For the
derivative use Parseval on the shifted derivative and restore the
potential by integration by parts. Both series converge.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two convergent sums in (2D.4) on arbitrary continuous profiles
with continuous weighted derivative. -/
theorem self_zonal_first (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let h := selfZonalH (selfZonalCoeff ν f)
    HasSum (fun j => h j ^ 2) (∫ t, s t * f t ^ 2 ∂ν) ∧
      HasSum (fun j : ℕ => (j : ℝ) * (j + 3) * h j ^ 2)
        ((∫ t, D t ^ 2 ∂ν) - (∫ t, (8 - 10 * s t) * f t ^ 2 ∂ν)) := by
  intro ν s h
  have hfz : ContinuousOn (fun t => t * f t) (Icc (-1) 1) := continuousOn_id.mul hf
  refine ⟨?_, ?_⟩
  · have hs := self_zonal_mass (self_zonal_parseval a ha hf)
      (self_zonal_parseval a ha hfz) (fun j => self_zonal_mul a ha hf j)
    rw [self_zonal_difference a ha hf] at hs
    exact hs
  · have hc : ContinuousOn (fun t => D t - 2 * t * f t) (Icc (-1) 1) :=
      hD.sub ((continuousOn_const.mul continuousOn_id).mul hf)
    have hs := self_zonal_parseval a ha hc
    refine (hasSum_nat_add_iff' 1).mp ?_
    rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_mul, sub_zero]
    unfold s ν
    rw [self_zonal_square a ha hf hD hd, add_sub_cancel_left]
    refine hs.congr_fun fun j => ?_
    rw [self_zonal_factor a ha hf hD hd, mul_pow, Real.sq_sqrt (by positivity)]
    unfold h ν
    push_cast
    ring

end HarmonicMap
