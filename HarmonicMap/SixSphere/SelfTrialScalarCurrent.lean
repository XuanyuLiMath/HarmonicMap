module

public import HarmonicMap.SixSphere.SelfTrialGradient
public import HarmonicMap.SixSphere.SelfTrialScalar
public import HarmonicMap.SixSphere.SelfTrialWeightedTrace
import HarmonicMap.Link.Hessian
import Mathlib.Tactic.Ring

/-!
# Evaluation of the scalar term in (W7)

III.2A.4, `main.tex` lines 10737–10753. The product derivative and the
weighted trace identity give the two parts of the scalar integral.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The projected scalar form in ambient coordinates, without a pole denominator. -/
theorem self_trial_scalar_current {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (b₀ : ℝ) :
    let z := fun ξ => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let v := fun ξ => k ξ • T ξ
    let R := currentPairing (d := 6) u (fun x => T x) T
    let D := fun ξ => 5.25 * k ξ ^ 2 - 4 * b₀ * z ξ ^ 2 * k ξ +
      4 * b₀ ^ 2 * z ξ ^ 2 * (1 - z ξ ^ 2)
    let Q := fun ξ => D ξ * τ ξ ^ 2 + k ξ ^ 2 * (‖T.adjoint (u ξ)‖ ^ 2 - R ξ)
    Integrable (fun ξ : 𝕊 => Q ξ) μ ∧
      scalarJacobiForm (hShift 6) u (fun ξ => ⟪u ξ, v ξ⟫) = ∫ ξ : 𝕊, Q ξ ∂μ := by
  intro z k τ v R D Q
  let A := fun ξ : 𝕊 => (12.25 * k ξ ^ 2 + gradNormSq (homExt k) ξ) * τ ξ ^ 2
  let B := fun ξ : 𝕊 => k ξ ^ 2 * R ξ +
    (7 * k ξ ^ 2 + 4 * b₀ * z ξ ^ 2 * k ξ) * τ ξ ^ 2 - k ξ ^ 2 * ‖T.adjoint (u ξ)‖ ^ 2
  obtain ⟨hk, hd⟩ := self_trial_gradient a ha b₀
  have cz : Continuous (fun ξ : 𝕊 => z ξ) := continuous_subtype_val.inner continuous_const
  have ck : Continuous (fun ξ : 𝕊 => k ξ) := continuous_sphere_restrict hk.continuousOn
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cτ : Continuous (fun ξ : 𝕊 => τ ξ) := cu.inner (T.continuous.comp continuous_subtype_val)
  have cg : Continuous (fun ξ : 𝕊 => gradNormSq (homExt k) ξ) :=
    (continuousOn_gradNormSq hk).comp_continuous continuous_subtype_val
      fun ξ => ne_zero_of_mem_unit_sphere ξ
  have ca : Continuous A :=
    ((continuous_const.mul (ck.pow 2)).add cg).mul (cτ.pow 2)
  have iA := integrable_sphere_of_continuous 6 _ ca
  have hR : Integrable (fun ξ : 𝕊 => k ξ ^ 2 * R ξ) μ := by
    have cw : ContDiffOn ℝ ∞ (homExt fun x => k x ^ 2 • T x) {0}ᶜ :=
      (hk.pow 2).smul (contDiffOn_homExt_clm T)
    refine (integrable_currentPairing hu.contDiffOn cw T).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [R, currentPairing, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have iB : Integrable B μ := by
    refine (hR.add (integrable_sphere_of_continuous 6
      (fun ξ : 𝕊 => (7 * k ξ ^ 2 + 4 * b₀ * z ξ ^ 2 * k ξ) * τ ξ ^ 2)
      (((continuous_const.mul (ck.pow 2)).add
        ((continuous_const.mul (cz.pow 2)).mul ck)).mul (cτ.pow 2)))).sub
      (integrable_sphere_of_continuous 6 _ ((ck.pow 2).mul
        ((T.adjoint.continuous.comp cu).norm.pow 2)))
  have he (ξ : 𝕊) : A ξ - B ξ = Q ξ := by
    have hg : gradNormSq (homExt k) ξ = 4 * b₀ ^ 2 * z ξ ^ 2 * (1 - z ξ ^ 2) :=
      (hd ξ ξ.property).2
    unfold A B Q D
    rw [hg]
    ring
  refine ⟨(iA.sub iB).congr (Filter.Eventually.of_forall he), ?_⟩
  refine (self_trial_scalar hu hharm T k hk).trans ?_
  have ht := self_trial_weighted_trace hu a T hT b₀
  dsimp only at ht
  rw [ht, ← integral_sub iA iB]
  exact integral_congr_ae (Filter.Eventually.of_forall he)

end HarmonicMap
