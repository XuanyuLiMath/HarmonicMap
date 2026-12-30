module

public import HarmonicMap.Defs.SelfLH
public import HarmonicMap.SixSphere.SelfXOIntegrable
public import HarmonicMap.SixSphere.SelfZonalBasic
import Mathlib.Tactic.FunProp

/-!
# Scalar coordinates of the projected quadratic

III.6B.1 of `main.tex`. Projecting the product with the radius
commutes with evaluation against a fixed vector. The coefficient
of Q is taken before subtracting the projection.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem lh_inner {ν : Measure ℝ} {G : ℝ → E} (hi : Integrable G ν) (w : E) :
    ⟪∫ t, G t ∂ν, w⟫ = ∫ t, ⟪G t, w⟫ ∂ν := by
  rw [real_inner_comm, ← integral_inner hi]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

/-- Apply a linear functional to both terms of the projected radius product in (EV3). -/
theorem self_lh_inner (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → E}
    (hf : ContinuousOn F (Icc (-1) 1)) (w : E) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let G := fun t => r t * ⟪F t, w⟫
    (∀ t, ⟪selfLHRem ν F t, w⟫ = G t - selfLEProj ν G t) ∧
      ⟪selfLHQ ν F, w⟫ = selfZonalCoeff ν G 2 := by
  intro ν r G
  have cr : Continuous r := by unfold r; fun_prop
  have cq := self_zonal_continuous 2
  have hi : Integrable (fun t => r t • F t) ν := self_xo_integrable a ha (by fun_prop)
  have hj : Integrable (fun t => (t ^ 2 - 1 / 7 : ℝ) • r t • F t) ν :=
    self_xo_integrable a ha (by fun_prop)
  have hk : Integrable (fun t => (selfZonal 2 t * r t) • F t) ν :=
    self_xo_integrable a ha (by fun_prop)
  constructor
  · intro t
    change ⟪r t • F t - selfLHProj ν (fun z => r z • F z) t, w⟫ = _
    rw [inner_sub_left, selfLHProj, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, lh_inner hi, lh_inner hj]
    simp only [real_inner_smul_left, selfLEProj, G]
  · unfold selfLHQ selfZonalCoeff
    rw [lh_inner hk]
    simp only [real_inner_smul_left, G, mul_assoc]

omit [CompleteSpace E] in
/-- The two-mode residual stays continuous at the poles. -/
theorem self_lh_continuous (ν : Measure ℝ) {F : ℝ → E} (hf : ContinuousOn F (Icc (-1) 1)) :
    ContinuousOn (selfLHRem ν F) (Icc (-1) 1) := by
  unfold selfLHRem selfLHProj
  fun_prop

end HarmonicMap
