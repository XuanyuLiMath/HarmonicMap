module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adding the derivatives in the even comparison

III.5A.3 of `main.tex`. Apply the Frobenius identity to the weighted derivative matrix.
The rounding of the radial coefficient to 6.3536 is made only in the lower bound.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Insert the derivatives and change from the raw angular matrix to its three parts. -/
theorem self_ak_even_retain (a : 𝔼) (ha : ‖a‖ = 1)
    {E : ℝ → 𝕄} (cE : ContinuousOn E (Icc (-1) 1))
    {G C : ℝ → ℝ} {K : ℝ} :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let U := fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * (‖E t‖ ^ 2 / 6)
    let V := fun t => (6.3536 + 1.14 * (1 - t ^ 2)) *
      (‖selfAKSym (E t)‖ ^ 2 + ‖selfAKSkew (E t)‖ ^ 2 + selfAKTrace (E t) ^ 2)
    Integrable G ρ → Integrable C ρ → K + (∫ t, C t ∂ρ) ≤ (∫ t, G t ∂ρ) →
    Integrable (fun t => U t + G t) ρ ∧ Integrable (fun t => V t + C t) ρ ∧
      K + (∫ t, V t + C t ∂ρ) ≤ ∫ t, U t + G t ∂ρ := by
  intro ρ U V iG iC h
  let A := fun t => (6.3536 + 1.14 * (1 - t ^ 2)) * (‖E t‖ ^ 2 / 6)
  have he : V = A := by
    funext t
    unfold A V
    rw [(self_ak_frame (E t)).2.2.2.2]
    ring
  have iU : Integrable U ρ := self_pair_integrable a ha (by unfold U; fun_prop)
  have iV : Integrable V ρ := by
    rw [he]
    exact self_pair_integrable a ha (by unfold A; fun_prop)
  have hv : (∫ t, V t ∂ρ) ≤ (∫ t, U t ∂ρ) := by
    apply integral_mono iV iU
    intro t
    rw [he]
    unfold A U
    exact mul_le_mul_of_nonneg_right (add_le_add_left
      (by norm_num [selfWRBc] : (6.3536 : ℝ) ≤ selfWRBc) _) (by positivity)
  refine ⟨iU.add iG, iV.add iC, ?_⟩
  rw [integral_add iV iC, integral_add iU iG]
  linarith only [h, hv]

end HarmonicMap
