module

public import HarmonicMap.SixSphere.SelfMGGap
public import HarmonicMap.SixSphere.SelfMGMode
public import HarmonicMap.SixSphere.SelfMGOrthogonal
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Subtracting an arbitrary third mode

III.6B.4 of `main.tex`. The shifted profile is even, has
the prescribed derivative and stays orthogonal to the radius.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Positivity holds at every real translate in the third mode. -/
theorem self_mg_shift (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t)
    (q : ℝ)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, Real.sqrt (1 - t ^ 2) * W t ∂ν) = 0 →
      0 ≤ selfMGBase ν (fun t => W t - q * selfMGThree t)
        (fun t => D t - q * selfMGT t) := by
  intro ν h₀
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let U := fun t => W t - q * selfMGThree t
  let V := fun t => D t - q * selfMGT t
  obtain ⟨h₃, hT, -, hp, ht⟩ := self_mg_mode
  have cu : ContinuousOn U (Icc (-1) 1) :=
    hw.sub ((continuousOn_const (c := q)).mul h₃.continuousOn)
  have cv : ContinuousOn V (Icc (-1) 1) :=
    hD.sub ((continuousOn_const (c := q)).mul hT.continuousOn)
  have eu (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : U (-t) = U t := by
    unfold U
    rw [he t ht, hp]
  have du (t : ℝ) (hi : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt U (V t / (1 - t ^ 2)) t := by
    refine ((hd t hi).sub ((ht t hi).const_mul q)).congr_deriv ?_
    unfold V
    ring
  have hu : (∫ t, Real.sqrt (1 - t ^ 2) * U t ∂ν) = 0 := by
    have hr : Continuous r := by unfold r; fun_prop
    have i₁ : Integrable (fun t => r t * W t) ν :=
      self_pair_integrable a ha (hr.continuousOn.mul hw)
    have i₂ : Integrable (fun t => r t * selfMGThree t) ν :=
      self_pair_integrable a ha (hr.continuousOn.mul h₃.continuousOn)
    have e (t : ℝ) : Real.sqrt (1 - t ^ 2) * U t = r t * W t - q * (r t * selfMGThree t) := by
      unfold U r
      ring
    have h₁ : (∫ t, r t * selfMGThree t ∂ν) = 0 := (self_mg_orthogonal a ha).2.2.1
    simp_rw [e]
    rw [integral_sub i₁ (i₂.const_mul _), integral_const_mul, h₁, mul_zero, sub_zero]
    exact h₀
  exact (self_mg_gap a ha cu cv eu du hu).1

end HarmonicMap
