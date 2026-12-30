module

public import HarmonicMap.SixSphere.SelfXYOneDerivative
import HarmonicMap.Link.ColumnForms
import HarmonicMap.SixSphere.SelfTrialGradient
import Mathlib.Tactic.FunProp

/-!
# Continuity of the seventh-column bracket

III.4C.1, `main.tex` lines 14559–14582. Use the ambient expression
from (XY) for continuity, including at the poles.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1

/-- Both the bracket and the axial energy density are continuous on the sphere. -/
theorem self_xy_one_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (j : 𝔼) :
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.1 * Z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let dk := fun ξ => 6 - 2 * 0.1 + 24 * 0.1 * Z ξ ^ 2
    let W := fun ξ => 6.25 * k ξ * ⟪ξ, j⟫ - ⟪ξ, j⟫ *
      (3 * gradInner (homExt u) (homExt v) ξ - dk ξ * ⟪u ξ, T ξ⟫) -
        ⟪u ξ, conformalField v j ξ⟫
    (Continuous fun ξ : 𝕊 => W ξ) ∧
      Continuous fun ξ : 𝕊 => ‖conformalField u a ξ‖ ^ 2 := by
  intro Z k v dk W
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ :=
    (self_trial_gradient a ha 0.1).1.smul (contDiffOn_homExt_clm (d := 6) T)
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have ce := continuous_sphere_restrict
    (contDiffOn_homExt_conformalField hv j).continuousOn
  have cg : Continuous fun ξ : 𝕊 => gradInner (homExt u) (homExt v) ξ :=
    (continuousOn_gradInner hu.contDiffOn hv isOpen_compl_singleton).comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have ck : Continuous fun ξ : 𝕊 => k ξ := by unfold k Z; fun_prop
  have cd : Continuous fun ξ : 𝕊 => dk ξ := by unfold dk Z; fun_prop
  have cj : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), j⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have ct : Continuous fun ξ : 𝕊 => T ξ := T.continuous.comp continuous_subtype_val
  exact ⟨(((continuous_const.mul ck).mul cj).sub
    (cj.mul ((continuous_const.mul cg).sub (cd.mul (cu.inner ct))))).sub (cu.inner ce),
    (continuous_sphere_restrict
      (contDiffOn_homExt_conformalField hu.contDiffOn a).continuousOn).norm.pow 2⟩

end HarmonicMap
