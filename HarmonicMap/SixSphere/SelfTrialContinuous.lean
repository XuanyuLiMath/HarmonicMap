module

public import HarmonicMap.Defs.SixSphereArray
import HarmonicMap.Link.Hessian

/-!
# Continuity of the current and height energy in the trial form

III.2A.4, `main.tex` lines 10735–10770. Both densities are continuous
on the full sphere before changing to angular coordinates.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1

/-- Continuity of the current paired against the same linear map in both slots. -/
theorem self_trial_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (T : 𝔼 →L[ℝ] 𝔼) :
    Continuous (fun ξ : 𝕊 => currentPairing (d := 6) u (fun x => T x) T ξ) := by
  have cu : Continuous (fun ξ : 𝕊 => u ξ) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cT : Continuous (fun ξ : 𝕊 => T ξ) := T.continuous.comp continuous_subtype_val
  have cd (v : 𝔼) : Continuous (fun ξ : 𝕊 => conformalField u v ξ) :=
    (contDiffOn_conformalField hu.contDiffOn v).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ
  unfold currentPairing
  exact continuous_finsetSum _ fun i _ =>
    ((cu.inner cT).mul ((cd _).inner continuous_const)).sub
      ((cu.inner continuous_const).mul ((cd _).inner cT))

/-- Continuity of the squared gradient of any scalar target component. -/
theorem self_trial_gradient_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (b : 𝔼) :
    Continuous (fun ξ : 𝕊 => gradNormSq (homExt (fun x => (⟪u x, b⟫ : ℝ))) ξ) := by
  have hb : ContDiffOn ℝ ∞ (homExt fun x => (⟪u x, b⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ contDiffOn_const
  exact (continuousOn_gradNormSq hb).comp_continuous continuous_subtype_val
    fun ξ => ne_zero_of_mem_unit_sphere ξ

end HarmonicMap
