module

public import HarmonicMap.SixSphere.SelfSCMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The scalar test of the linear current

III.5C.3 of `main.tex`. Use the two projected moments to recover the
constant part of the linear functional.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- Exact value of the scalar term, before adding the constant with coefficient −75. -/
theorem self_sc_constant (a : 𝔼) (ha : ‖a‖ = 1) (j : 𝔽) {F : ℝ → 𝔽} {m b : 𝔽}
    (hF : ContinuousOn F (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ i, (∫ t, F t i ∂ν) = m i) →
    (∀ i, 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i) →
    (∫ t, -2 * (8.67 + 1.02 * t ^ 2) * ⟪F t, j⟫ ∂ν) =
      -2 * (8.67 + 1.02 / 7) * ⟪m, j⟫ - 2.04 / 14 * ⟪b, j⟫ := by
  intro ν hm hb
  let s := fun t : ℝ => 1 - t ^ 2
  have hc (i : Fin 6) : ContinuousOn (fun t => F t i) (Icc (-1) 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 6 => ℝ) i).comp_continuousOn hF
  obtain ⟨hi, hj, h₁, h₂⟩ := self_sc_moments a ha (m := m) (b := b) hc hm hb
  have h (t : ℝ) : -2 * (8.67 + 1.02 * t ^ 2) * ⟪F t, j⟫ =
      -19.38 * ⟪j, F t⟫ + 2.04 * ⟪j, s t • F t⟫ := by
    rw [real_inner_smul_right, real_inner_comm j]
    unfold s
    ring
  simp_rw [h]
  rw [integral_add ((hi.const_inner j).const_mul _) ((hj.const_inner j).const_mul _),
    integral_const_mul, integral_const_mul, integral_inner hi, integral_inner hj,
    h₁, h₂, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm m j, real_inner_comm b j]
  ring

end HarmonicMap
