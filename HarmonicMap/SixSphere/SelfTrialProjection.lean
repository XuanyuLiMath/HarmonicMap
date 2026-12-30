module

public import HarmonicMap.Defs.SixSphereArray
import HarmonicMap.Link.EqAll
import HarmonicMap.Link.Hessian
import HarmonicMap.Sphere.Ladder
import Mathlib.Tactic.Ring

/-!
# The projection column in the angular trial

III.2A.4, `main.tex` lines 10754–10772. The squared gradient of the
projected unit vector and the potential each contribute a copy of the
height-weighted energy. Rellich's identity converts both to the energy
of the scalar height.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The shifted form of a single column of the tangential projection. -/
theorem self_trial_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : 𝔼) (hb : ‖b‖ = 1) :
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let P := arrayColumn (d := 6) u u 0 b
    shiftedJacobiForm (hShift 6) u P = 25 / 4 - linkEnergy u +
      ∫ ξ, 3 * gradNormSq (homExt y) ξ - 25 / 4 * y ξ ^ 2 ∂μ := by
  intro y P
  let E := fun ξ : 𝕊 => gradNormSq (homExt u) ξ
  let D := fun ξ : 𝕊 => gradNormSq (homExt y) ξ
  let Y := fun ξ : 𝕊 => y ξ ^ 2
  have hp (ξ : 𝔼) (hξ : ξ ∈ sphere 0 1) : P ξ = b - ⟪u ξ, b⟫ • u ξ := by
    simp only [P, arrayColumn, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ), one_pow, one_smul,
      conformalField, map_zero, zero_apply, add_zero]
  have ht (ξ : 𝕊) : gradNormSq (homExt P) ξ + (hShift 6 - E ξ) * ‖P ξ‖ ^ 2 =
      (25 / 4 - E ξ) + (D ξ + 2 * (E ξ * Y ξ) - 25 / 4 * Y ξ) := by
    rw [gradNormSq_homExt_congr (g := fun x => b - ⟪u x, b⟫ • u x) hp ξ.2, hp _ ξ.2,
      gradNormSq_homExt_proj u hu b ξ.2, normSq_proj_unit u hu hb ξ.2,
      show hShift 6 = 25 / 4 by norm_num [hShift]]
    simp only [E, D, Y, y, real_inner_comm b]
    ring
  have hr : (∫ ξ, D ξ ∂μ) = ∫ ξ, E ξ * Y ξ ∂μ := by
    simpa only [D, E, Y, y, real_inner_comm b] using rellich_inner_link u hu hharm b
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have ce : Continuous E :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val
      fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have cy : Continuous Y := (continuous_sphere_restrict hy.continuousOn).pow 2
  have ie := integrable_sphere_of_continuous 6 _ ce
  have idy : Integrable D μ := integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq hy)
  have iy := (integrable_sphere_of_continuous 6 _ cy).const_mul (25 / 4)
  have izy : Integrable (fun ξ => 2 * (E ξ * Y ξ)) μ :=
    (integrable_sphere_of_continuous 6 _ (ce.mul cy)).const_mul 2
  have isum : Integrable (fun ξ => D ξ + 2 * (E ξ * Y ξ)) μ := idy.add izy
  have ic : Integrable (fun _ : 𝕊 => (25 / 4 : ℝ)) μ := integrable_const _
  unfold shiftedJacobiForm linkEnergy
  rw [integral_congr_ae (Filter.Eventually.of_forall ht),
    integral_add (ic.sub' ie) (isum.sub' iy), integral_sub ic ie,
    integral_sub isum iy, integral_add idy izy,
    integral_sub (idy.const_mul 3) iy, integral_const_mul 2, integral_const_mul 3,
    integral_const, probReal_univ, one_smul, ← hr]
  ring

end HarmonicMap
