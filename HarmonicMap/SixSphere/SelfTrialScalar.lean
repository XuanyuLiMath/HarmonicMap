module

public import HarmonicMap.Link.ColumnForms
public import HarmonicMap.Link.Array
import HarmonicMap.Sphere.EnergyProduct
import HarmonicMap.Link.Hessian
import Mathlib.Tactic.Ring

/-!
# The scalar part of the angular trial rotation

III.2A.4, `main.tex` lines 10737–10753. Move the multiplier to the
second argument of the scalar form. Its squared gradient is the only
additional term.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Separate the derivative of the weight from the linear rotation moment. -/
theorem self_trial_scalar {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (T : 𝔼 →L[ℝ] 𝔼) (k : 𝔼 → ℝ) (hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ) :
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let D := fun ξ => ∑ i : Fin 7, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
      T (EuclideanSpace.single i 1)⟫
    let v := fun ξ => k ξ • T ξ
    scalarJacobiForm (hShift 6) u (fun ξ => ⟪u ξ, v ξ⟫) =
      (∫ ξ : 𝕊, (12.25 * k ξ ^ 2 + gradNormSq (homExt k) ξ) * τ ξ ^ 2 ∂μ) -
        2 * ∫ ξ : 𝕊, k ξ ^ 2 * τ ξ * D ξ ∂μ := by
  intro τ D v
  let ψ := fun ξ => k ξ ^ 2 * τ ξ
  let h := hShift 6
  let A := fun ξ => h - gradNormSq (homExt u) ξ
  have hτ : ContDiffOn ℝ ∞ (homExt τ) {0}ᶜ :=
    hu.contDiffOn.inner ℝ (contDiffOn_homExt_clm T)
  have hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ := (hk.pow 2).mul hτ
  have cA : ContinuousOn A {0}ᶜ :=
    continuousOn_const.sub (continuousOn_gradNormSq hu.contDiffOn)
  have i₁ : Integrable (fun ξ : 𝕊 => gradInner (homExt τ) (homExt ψ) ξ +
      A ξ * (τ ξ * ψ ξ)) μ := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm (ψ _)] using
      integrable_gradInner_add_mul cA hτ hψ
  have ck : Continuous fun ξ : 𝕊 => k ξ := continuous_sphere_restrict hk.continuousOn
  have cτ : Continuous fun ξ : 𝕊 => τ ξ := continuous_sphere_restrict hτ.continuousOn
  have cg : Continuous fun ξ : 𝕊 => gradNormSq (homExt k) ξ :=
    (continuousOn_gradNormSq hk).comp_continuous continuous_subtype_val
      fun ξ => ne_zero_of_mem_unit_sphere ξ
  have i₂ : Integrable (fun ξ : 𝕊 => τ ξ ^ 2 * gradNormSq (homExt k) ξ) μ :=
    integrable_sphere_of_continuous 6 _ ((cτ.pow 2).mul cg)
  have hd : Continuous fun ξ : 𝕊 => D ξ := by
    unfold D
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((contDiffOn_conformalField hu.contDiffOn _).continuousOn.comp_continuous
      continuous_subtype_val (fun ξ => ne_zero_of_mem_unit_sphere ξ)).inner continuous_const
  have i₃ : Integrable (fun ξ : 𝕊 => k ξ ^ 2 * τ ξ * D ξ) μ :=
    integrable_sphere_of_continuous 6 _ (((ck.pow 2).mul cτ).mul hd)
  have i₄ : Integrable (fun ξ : 𝕊 => (12.25 * k ξ ^ 2 +
      gradNormSq (homExt k) ξ) * τ ξ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      (((continuous_const.mul (ck.pow 2)).add cg).mul (cτ.pow 2))
  have hs : scalarJacobiForm h u (fun ξ => ⟪u ξ, v ξ⟫) =
      scalarJacobiBilin h u τ ψ + ∫ ξ : 𝕊, τ ξ ^ 2 * gradNormSq (homExt k) ξ ∂μ := by
    unfold scalarJacobiForm scalarJacobiBilin
    rw [← integral_add i₁ i₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have de := isOpen_compl_singleton.mem_nhds (ne_zero_of_mem_unit_sphere ξ)
    have hG := gradNormSq_mul_eq ((hk.contDiffAt de).differentiableAt (by simp))
      ((hτ.contDiffAt de).differentiableAt (by simp))
    have he : (fun ξ => (⟪u ξ, v ξ⟫ : ℝ)) = fun ξ => k ξ * τ ξ := by
      funext ξ
      simp only [v, τ, real_inner_smul_right]
    rw [he]
    change gradNormSq (fun x => homExt k x * homExt τ x) ξ +
      A ξ * (k ξ * τ ξ) ^ 2 = _
    rw [hG, homExt_apply_sphere (d := 6) τ ξ.property]
    change gradInner (homExt τ) (homExt ψ) ξ + τ ξ ^ 2 * gradNormSq (homExt k) ξ +
      A ξ * (k ξ * τ ξ) ^ 2 =
        gradInner (homExt τ) (homExt ψ) ξ + A ξ * (τ ξ * ψ ξ) +
          τ ξ ^ 2 * gradNormSq (homExt k) ξ
    unfold ψ A
    ring
  have i₅ : Integrable (fun ξ : 𝕊 => ψ ξ * (((6 : ℕ) + h) * τ ξ - 2 * D ξ)) μ :=
    integrable_sphere_of_continuous 6 _ ((continuous_sphere_restrict hψ.continuousOn).mul
      ((continuous_const.mul cτ).sub (continuous_const.mul hd)))
  have he : scalarJacobiBilin h u τ ψ =
      ∫ ξ : 𝕊, ψ ξ * (((6 : ℕ) + h) * τ ξ - 2 * D ξ) ∂μ :=
    scalarJacobiBilin_inner_clm hu hharm h T hψ
  rw [hs, he, ← integral_add i₅ i₂, ← integral_const_mul, ← integral_sub i₄ (i₃.const_mul 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  unfold ψ h
  norm_num only [hShift, Nat.cast_ofNat]
  ring

end HarmonicMap
