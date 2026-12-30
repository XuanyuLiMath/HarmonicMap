module

public import HarmonicMap.Defs.SelfLR
public import HarmonicMap.SixSphere.SelfLLCoeff
import HarmonicMap.SixSphere.SelfZonalOrtho
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Vanishing coefficients of the radial remainder

III.6B.3 of `main.tex`. The retained polynomial reproduces the
constant, second and fourth coefficients of the fixed source.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The fixed source left for the reserve is orthogonal to all three retained modes. -/
theorem self_lr_tail_coeff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : 𝔼) (ha : ‖a‖ = 1) {g : ℝ → E}
    (hg : ContinuousOn g (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfLLCoeff ν (selfLRTail ν g) 0 = 0 ∧ selfLLCoeff ν (selfLRTail ν g) 2 = 0 ∧
      selfLLCoeff ν (selfLRTail ν g) 4 = 0 := by
  intro ν
  let c := selfLLCoeff ν g
  have h (j : ℕ) : selfLLCoeff ν (selfLRTail ν g) j = c j -
      ((if 0 = j then (1 : ℝ) else 0) • c 0 + (if 2 = j then (1 : ℝ) else 0) • c 2 +
        (if 4 = j then (1 : ℝ) else 0) • c 4) := by
    let A := fun i t => (selfZonal j t * selfZonal i t) • c i
    have hi (i : ℕ) : Integrable (A i) ν :=
      self_xo_integrable a ha (((self_zonal_continuous j).mul
        (self_zonal_continuous i)).continuousOn.smul continuousOn_const)
    have he (i : ℕ) : (∫ t, A i t ∂ν) = (if i = j then (1 : ℝ) else 0) • c i := by
      unfold A
      rw [integral_smul_const]
      exact congrArg (· • c i) (self_zonal_ortho a ha i j)
    have iG : Integrable (fun t => selfZonal j t • g t) ν :=
      self_xo_integrable a ha ((self_zonal_continuous j).continuousOn.smul hg)
    have iB : Integrable (fun t => A 0 t + A 2 t) ν := (hi 0).add (hi 2)
    have iP : Integrable (fun t => A 0 t + A 2 t + A 4 t) ν := iB.add (hi 4)
    calc
      _ = ∫ t, selfZonal j t • g t - (A 0 t + A 2 t + A 4 t) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        have h₀ : selfZonal 0 t = 1 := by rw [selfZonal]
        simp only [selfLRTail, selfLRPoly, smul_sub, smul_add, smul_smul, A, h₀, mul_one, c]
      _ = _ := by
        rw [integral_sub iG iP, integral_add iB (hi 4), integral_add (hi 0) (hi 2), he, he, he]
        rfl
  simp [h]

end HarmonicMap
