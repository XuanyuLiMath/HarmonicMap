module

public import HarmonicMap.SixSphere.SelfAdjacentContinuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Integrability of the signed current and radial terms

III.2B.3, `main.tex` lines 11124–11151. Both expressions in the two
orders of integration are continuous on the closed cylinder.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋))

/-- Product integrability for an affine profile in the squared height. -/
theorem self_adjacent_data {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B C : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (c : 𝔽) (l m : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t (w : 𝔽) => B (r t • w) + t • a
    let U := fun t w => u (F t w)
    let V := fun t w => conformalField u a (F t w)
    let p := fun t w => C.toContinuousLinearMap.adjoint (U t w)
    let g := fun t w => (⟪w, p t w⟫ : ℝ)
    let G := fun t w => (⟪V t w, C w⟫ : ℝ)
    let b := C c
    let θ := fun w : 𝔽 => (⟪w, c⟫ : ℝ)
    let y := fun t w => (⟪U t w, b⟫ : ℝ)
    let Y := fun t w => (⟪V t w, b⟫ : ℝ)
    let R := fun t w =>
      (⟪fderiv ℝ (homExt (U t)) w (p t w - g t w • w), b⟫ : ℝ)
    let d := fun t : ℝ => l + m * t ^ 2
    let D := fun t : ℝ => 2 * (l - m) + 4 * m * t ^ 2
    let A := fun t : ℝ => (1 - 7 * t ^ 2) * D t + 2 * t ^ 2 * (1 - t ^ 2) * (4 * m)
    let Z := fun t w => -t * D t * (g t w * Y t w - y t w * G t w) +
      d t * (2 * R t w - 5 * g t w * y t w)
    let H := fun t w => t * D t * (G t w * (y t w - 2 * θ w) + g t w * Y t w) +
      A t * (g t w * (y t w - 2 * θ w))
    Integrable (fun q : ℝ × 𝕋 => Z q.1 q.2) (ν.prod σ) ∧
      Integrable (fun q : ℝ × 𝕋 => H q.1 q.2) (ν.prod σ) := by
  intro ν r F U V p g G b θ y Y R d D A Z H
  obtain ⟨cu, cv, cd⟩ := self_adjacent_continuous hu B a h ha
  have ct : ContinuousOn (fun q : ℝ × 𝕋 => q.1) 𝕂 := continuous_fst.continuousOn
  have cw : ContinuousOn (fun q : ℝ × 𝕋 => (q.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have cp : ContinuousOn (fun q : ℝ × 𝕋 => p q.1 q.2) 𝕂 :=
    C.toContinuousLinearMap.adjoint.continuous.comp_continuousOn cu
  have cg : ContinuousOn (fun q : ℝ × 𝕋 => g q.1 q.2) 𝕂 := cw.inner cp
  have cG : ContinuousOn (fun q : ℝ × 𝕋 => G q.1 q.2) 𝕂 :=
    cv.inner (C.continuous.comp_continuousOn cw)
  have cy : ContinuousOn (fun q : ℝ × 𝕋 => y q.1 q.2) 𝕂 := cu.inner continuousOn_const
  have cY : ContinuousOn (fun q : ℝ × 𝕋 => Y q.1 q.2) 𝕂 := cv.inner continuousOn_const
  have cR : ContinuousOn (fun q : ℝ × 𝕋 => R q.1 q.2) 𝕂 :=
    (cd _ (cp.sub (cg.smul cw))).inner continuousOn_const
  have cd₀ : ContinuousOn (fun q : ℝ × 𝕋 => d q.1) 𝕂 :=
    continuousOn_const.add (continuousOn_const.mul (ct.pow 2))
  have cD : ContinuousOn (fun q : ℝ × 𝕋 => D q.1) 𝕂 :=
    continuousOn_const.add (continuousOn_const.mul (ct.pow 2))
  have cA : ContinuousOn (fun q : ℝ × 𝕋 => A q.1) 𝕂 :=
    ((continuousOn_const.sub (continuousOn_const.mul (ct.pow 2))).mul cD).add
      (((continuousOn_const.mul (ct.pow 2)).mul (continuousOn_const.sub (ct.pow 2))).mul
        continuousOn_const)
  have cq : ContinuousOn (fun q : ℝ × 𝕋 => y q.1 q.2 - 2 * θ q.2) 𝕂 :=
    cy.sub (continuousOn_const.mul (cw.inner continuousOn_const))
  constructor
  · apply self_adjacent_integrable a ha
    exact ((ct.neg.mul cD).mul ((cg.mul cY).sub (cy.mul cG))).add
      (cd₀.mul ((continuousOn_const.mul cR).sub ((continuousOn_const.mul cg).mul cy)))
  · apply self_adjacent_integrable a ha
    exact ((ct.mul cD).mul ((cG.mul cq).add (cg.mul cY))).add (cA.mul (cg.mul cq))

end HarmonicMap
