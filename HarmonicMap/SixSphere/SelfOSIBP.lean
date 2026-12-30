module

public import HarmonicMap.SixSphere.SelfOHIBP
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integration by parts for a weight depending on the radius

III.5F.1 of `main.tex`, (5F.2). The squared radius times the
height derivative of the weight extends continuously to both poles.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The integrated cross term cancels the derivative of the radial weight. -/
theorem self_os_ibp (a : 𝔼) (ha : ‖a‖ = 1) {f F Q P : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hF : ContinuousOn F (Icc (-1) 1))
    (hf₀ : f 0 = 0)
    (df : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (F t / (1 - t ^ 2)) t)
    (dQ : ∀ r, HasDerivAt Q (P r) r) (cP : Continuous P) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let K := fun t => F t - s t * dslope f 0 t
    let Z := fun t => Q (r t)
    let W := fun t => t * Z t * (K t * f t + f t * K t) -
      ((6 - 9 * (1 - t ^ 2)) * Z t - t * (-t * r t * P (r t))) * f t * f t
    Integrable W ν ∧ (∫ t, W t ∂ν) = 0 := by
  intro ν s r K Z W
  let D := fun t => -t * r t * P (r t)
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have cZ : Continuous Z :=
    (continuous_iff_continuousAt.mpr (fun x => (dQ x).continuousAt)).comp cr
  have cD : Continuous D := (continuous_id.neg.mul cr).mul (cP.comp cr)
  have dr (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt r (-t * r t / s t) t := by
    have hs : 0 < s t := by
      unfold s
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    have hr : r t ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hr₂ : r t ^ 2 = s t := Real.sq_sqrt hs.le
    rw [← hr₂, sq, mul_div_mul_right _ _ hr]
    have ds : HasDerivAt s (-(2 * t)) t := by
      simpa using ((hasDerivAt_id' t).pow 2).const_sub 1
    refine (ds.sqrt hs.ne').congr_deriv ?_
    unfold r
    ring
  have dZ (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt Z (D t / s t) t := by
    refine ((dQ (r t)).comp t (dr t ht)).congr_deriv ?_
    unfold D
    ring
  obtain ⟨iL, iR, he⟩ := self_oh_ibp a ha hf hf cZ.continuousOn hF hF cD.continuousOn
    hf₀ hf₀ df df dZ
  refine ⟨iL.sub iR, ?_⟩
  unfold W
  rw [integral_sub iL iR, he, sub_self]

end HarmonicMap
