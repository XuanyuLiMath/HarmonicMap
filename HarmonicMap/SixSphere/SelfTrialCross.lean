module

public import HarmonicMap.Defs.ArrayPairing
import HarmonicMap.Link.ArrayLinear
import HarmonicMap.SixSphere.SelfTrialGradient
import HarmonicMap.SixSphere.SelfTrialLaplacian
import Mathlib.Tactic.Ring

/-!
# Mixed terms for the weighted linear trial

III.2A.4, `main.tex` lines 10730–10763. In the pairing with the projection,
Green's identity transfers the Laplacian to the trial field. In the pairing
with the conformal array the weight multiplies the current pointwise.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The projection and conformal pairings with the weighted linear trial in (W7). -/
theorem self_trial_cross {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (b₀ : ℝ) :
    let z := fun ξ => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let dk := fun ξ => 6 - 2 * b₀ + 24 * b₀ * z ξ ^ 2
    let R := currentPairing (d := 6) u (fun ξ => T ξ) T
    let K := reducedBilin (d := 6) 6 (hShift 6) u
    K v 0 u 0 = (∫ ξ, (37.5 * k ξ - 4 * dk ξ) * τ ξ ∂μ) ∧
      K v 0 0 T = 2.25 * ∫ ξ, k ξ * R ξ ∂μ := by
  intro z k v τ dk R K
  let e := EuclideanSpace.basisFun (Fin 7) ℝ
  have hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ := (self_trial_gradient a ha b₀).1
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ := hk.smul (contDiffOn_homExt_clm T)
  unfold K
  constructor
  · rw [reducedBilin_comm, reducedBilin_self hu hharm 6 (hShift 6) hv 0 e]
    simp only [zero_apply, inner_zero_right, Finset.sum_const_zero, mul_zero, add_zero]
    let E := fun ξ : 𝕊 => gradNormSq (homExt u) ξ
    let Q := fun ξ : 𝕊 => (⟪u ξ, v ξ⟫ : ℝ)
    have hE : (∫ ξ, E ξ * Q ξ ∂μ) = ∫ ξ, dk ξ * τ ξ ∂μ := by
      unfold E Q
      rw [← integral_gradInner_link hu hharm hv]
      simp only [gradInner_comm (homExt u) (homExt v)]
      rw [sphere_green_identity 6 v u hv hu.contDiffOn, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have hl : Δ (homExt v) (ξ : 𝔼) = -dk ξ • T ξ :=
        self_trial_laplacian a ha T hT b₀ ξ.2
      simp only [hl, real_inner_smul_left, real_inner_comm (T ξ), neg_mul, neg_neg, τ]
    have cE : Continuous E :=
      (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val
        fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
    have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
    have cQ : Continuous Q := cu.inner (continuous_sphere_restrict hv.continuousOn)
    have cz : Continuous (fun ξ : 𝕊 => z ξ) := continuous_subtype_val.inner continuous_const
    have cd : Continuous (fun ξ : 𝕊 => dk ξ) :=
      continuous_const.add (continuous_const.mul (cz.pow 2))
    have cτ : Continuous (fun ξ : 𝕊 => τ ξ) := cu.inner (T.continuous.comp continuous_subtype_val)
    have iQ := (integrable_sphere_of_continuous 6 _ cQ).const_mul 37.5
    have iE : Integrable (fun ξ => 4 * (E ξ * Q ξ)) μ :=
      (integrable_sphere_of_continuous 6 _ (cE.mul cQ)).const_mul 4
    have idk : Integrable (fun ξ : 𝕊 => 4 * (dk ξ * τ ξ)) μ :=
      (integrable_sphere_of_continuous 6 _ (cd.mul cτ)).const_mul 4
    have hp (ξ : 𝕊) : (6 * hShift 6 - (6 - 2) * gradNormSq (homExt u) ξ) * ⟪u ξ, v ξ⟫ =
        37.5 * Q ξ - 4 * (E ξ * Q ξ) := by
      rw [show hShift 6 = 6.25 by norm_num [hShift]]
      unfold E Q
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hp), integral_sub iQ iE,
      integral_const_mul 4, hE, ← integral_const_mul 4, ← integral_sub iQ idk]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Q, v, real_inner_smul_right, τ]
    ring
  · rw [reducedBilin_comm]
    have hr := reducedBilin_conformal hu hharm 6 (hShift 6) hv T 0 e
    simp only [zero_apply, inner_zero_right, zero_mul, Finset.sum_const_zero, add_zero] at hr
    refine hr.trans ?_
    rw [show hShift 6 - (6 : ℕ) + 2 = (2.25 : ℝ) by norm_num [hShift]]
    refine congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
    simp only [R, currentPairing, v, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end HarmonicMap
