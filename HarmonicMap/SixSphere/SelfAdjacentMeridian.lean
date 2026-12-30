module

public import HarmonicMap.SixSphere.SelfJCMeridian
public import HarmonicMap.SixSphere.SelfAdjacentRadial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Radial derivative of the adjacent angular terms

III.2B.3, `main.tex` lines 11124–11151. Combine the radial integrations
by parts on the product and on its term linear in the displacement.
Along a single meridian the two target directions are constant.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The divergence term for the product of two target components after a constant shift. -/
theorem self_adjacent_meridian {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (η : 𝕋) (b Ω : 𝔼) (θ l m : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t : ℝ => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let y := fun t => (⟪u (F t), b⟫ : ℝ)
    let g := fun t => (⟪u (F t), Ω⟫ : ℝ)
    let Y := fun t => (⟪conformalField u a (F t), b⟫ : ℝ)
    let G := fun t => (⟪conformalField u a (F t), Ω⟫ : ℝ)
    let w := fun t : ℝ => l + m * t ^ 2
    let I := fun t => t * w t * (G t * (y t - 2 * θ) + g t * Y t) +
      ((1 - 7 * t ^ 2) * w t + 2 * t ^ 2 * (1 - t ^ 2) * m) * (g t * (y t - 2 * θ))
    Integrable I ν ∧ (∫ t, I t ∂ν) = 0 := by
  intro ν F y g Y G w I
  obtain ⟨cy, cY, dy⟩ := self_jc_meridian hu B a h ha b η
  obtain ⟨cg, cG, dg⟩ := self_jc_meridian hu B a h ha Ω η
  let U := fun t => g t * (y t - 2 * θ)
  let D := fun t => G t * (y t - 2 * θ) + g t * Y t
  have cU : ContinuousOn U (Icc (-1) 1) := cg.mul (cy.sub continuousOn_const)
  have cD : ContinuousOn D (Icc (-1) 1) :=
    (cG.mul (cy.sub continuousOn_const)).add (cg.mul cY)
  have hD (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt U (D t / (1 - t ^ 2)) t := by
    have hy : HasDerivAt y (Y t / (1 - t ^ 2)) t := dy t ht
    have hg : HasDerivAt g (G t / (1 - t ^ 2)) t := dg t ht
    refine (hg.mul (hy.sub_const (2 * θ))).congr_deriv ?_
    unfold D
    ring
  exact self_adjacent_radial a ha cU cD hD l m

end HarmonicMap
