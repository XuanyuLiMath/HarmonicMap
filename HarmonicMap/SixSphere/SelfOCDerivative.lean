module

public import HarmonicMap.SixSphere.SelfOCComplement
public import HarmonicMap.SixSphere.SelfOCGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Odd couplings and their derivative costs

III.5D.3 of `main.tex`. Use the first odd gap once on each of
the lowering and remaining angular components.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The last two odd couplings in (LI) with the derivative terms of (HB). -/
theorem self_oc_derivative (a : 𝔼) (ha : ‖a‖ = 1)
    {F Y : ℝ → 𝔽} {Z : ℝ → E} (hf : ContinuousOn F (Icc (-1) 1))
    (hy : ContinuousOn Y (Icc (-1) 1)) (hz : ContinuousOn Z (Icc (-1) 1))
    {D : ℝ → 𝔽} {U : ℝ → E} (hd : ContinuousOn D (Icc (-1) 1))
    (hu : ContinuousOn U (Icc (-1) 1))
    (ey : ∀ t ∈ Icc (-1) 1, Y (-t) = -Y t) (ez : ∀ t ∈ Icc (-1) 1, Z (-t) = -Z t)
    (dy : ∀ t ∈ Ioo (-1) 1, HasDerivAt Y ((1 - t ^ 2)⁻¹ • D t) t)
    (dz : ∀ t ∈ Ioo (-1) 1, HasDerivAt Z ((1 - t ^ 2)⁻¹ • U t) t)
    (M : 𝔽 →L[ℝ] 𝔽) (N : 𝔽 →L[ℝ] E) {p : ℝ} (hp : 0 ≤ p)
    (hm : ∀ w, ‖M w‖ ≤ 3.56 * p * ‖w‖) (hn : ∀ w, ‖N w‖ ≤ 7.114 * p * ‖w‖) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let T := fun t => Real.sqrt 5 / 12 * r t * (60.3075 - 6.477 * s t - 0.2805 * s t ^ 2)
    let I := fun t => 2 * r t * (⟪M (F t), Y t⟫ + ⟪N (F t), Z t⟫ - T t * ⟪F t, Y t⟫)
    let B := fun t => 6.3536 + 1.14 * s t
    (∫ t, t • F t ∂ν) = 0 → Integrable I ν ∧
      -(3.26 + 5.76 * p ^ 2) * (∫ t, s t * ‖F t‖ ^ 2 ∂ν) -
        7 * (∫ t, ‖Y t‖ ^ 2 ∂ν) - 5.6 * (∫ t, ‖Z t‖ ^ 2 ∂ν) ≤
        (∫ t, I t ∂ν) + (∫ t, B t * ‖D t - dslope Y 0 t‖ ^ 2 ∂ν) +
          (∫ t, B t * ‖U t - dslope Z 0 t‖ ^ 2 ∂ν) := by
  intro ν s r T I B h₀
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨i, h⟩ := self_oc_complement a ha hf hy hz M N hp hm hn h₀
  exact ⟨i, h.trans (add_le_add (add_le_add le_rfl (self_oc_gap a ha hy hd ey dy le_rfl))
    (self_oc_gap a ha hz hu ez dz le_rfl))⟩

end HarmonicMap
