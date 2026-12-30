module

public import HarmonicMap.Defs.ArrayPairing
import HarmonicMap.SixSphere.SelfStrongColumnSplit
import HarmonicMap.SixSphere.SelfMeanWeighted
import HarmonicMap.Link.ArrayLinear
import Mathlib.Tactic.Ring

/-!
# Constant target rotation in the seventh column

III.2B.1, `main.tex` lines 10934–10942. For two fields perpendicular
to the last target axis the mixed axial term vanishes. A constant
rotation then contributes only the shift in both remaining terms.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The seventh-column pairing of a transverse field with a constant strong rotation. -/
theorem self_strong_rotation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) (b j : 𝔼)
    (hb : ‖b‖ = 1) (hj : ⟪j, b⟫ = (0 : ℝ)) {v : 𝔼 → 𝔼}
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (ho : ∀ ξ, ⟪v ξ, b⟫ = (0 : ℝ)) :
    shiftedJacobiBilin h u (arrayColumn (d := 6) u v 0 b)
      (arrayColumn (d := 6) u (fun _ => j) 0 b) =
      ∫ ξ : 𝕊, h * (⟪u ξ, v ξ⟫ * ⟪u ξ, j⟫ + ⟪u ξ, b⟫ ^ 2 * ⟪j, v ξ⟫) ∂μ := by
  have hc : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 => j) {0}ᶜ := contDiffOn_const
  have hq : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, v ξ⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ hv
  have hz : scalarJacobiBilin h u (fun ξ => ⟪u ξ, j⟫) (fun _ => 0) = 0 := by
    have h₀ : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 => (0 : ℝ)) {0}ᶜ := contDiffOn_const
    rw [scalarJacobiBilin_const hu hharm h j h₀]
    simp
  have hd (ξ : 𝔼) : gradInner (homExt fun _ : 𝔼 => j) (homExt v) ξ = 0 := by
    have he : homExt (fun _ : 𝔼 => j) = fun _ => j := rfl
    simp [gradInner, he]
  have hs := self_strong_column_split hu h b hb hc (fun _ => hj) hv
  dsimp only at hs
  rw [shiftedJacobiBilin_comm, hs, scalarJacobiBilin_const hu hharm h j hq,
    self_mean_weighted hu hharm h b hc hv]
  simp only [real_inner_smul_left, ho, mul_zero, hz, sub_zero, hd, zero_add]
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cv := continuous_sphere_restrict hv.continuousOn
  have i₁ : Integrable (fun ξ : 𝕊 => ⟪u ξ, j⟫ * ⟪u ξ, v ξ⟫) μ :=
    integrable_sphere_of_continuous 6 _ ((cu.inner continuous_const).mul (cu.inner cv))
  have i₂ : Integrable (fun ξ : 𝕊 => ⟪u ξ, b⟫ ^ 2 * (h * ⟪j, v ξ⟫)) μ :=
    integrable_sphere_of_continuous 6 _ (((cu.inner continuous_const).pow 2).mul
      (continuous_const.mul (continuous_const.inner cv)))
  rw [← integral_const_mul, ← integral_add (i₁.const_mul h) i₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)

end HarmonicMap
