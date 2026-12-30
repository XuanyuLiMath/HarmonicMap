module

public import HarmonicMap.SixSphere.SelfXYOneLow
public import HarmonicMap.SixSphere.SelfXYOneHigh
public import HarmonicMap.SixSphere.SelfXYOneTriangle
public import HarmonicMap.SixSphere.SelfXYOneLast
public import HarmonicMap.SixSphere.SelfXYOneSliceCost
import HarmonicMap.Link.Hessian
import Mathlib.Tactic.Ring

/-!
# The seventh-column bracket at fixed height

III.4C.1, (XY1) of `main.tex`. Subtract the constant vector F in the
multiplier term. This leaves a parity split in the first term and
a cancellation with the second term after angular averaging.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Both angular costs of L on one sphere of fixed height. -/
theorem self_xy_one_slice {B V : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hV : Continuous fun η : 𝕋 => V η) (j : 𝔽) (L : ℝ) {D k t : ℝ}
    (hk : 1 ≤ k) (hk' : k ≤ 1.1) (hd : 0 ≤ D) (hd' : D ≤ 6.8)
    (hu : 0 ≤ D / (3 * k)) (hu' : D / (3 * k) ≤ 2.27) (ht : |t| ≤ 3.3) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let T := fun η : 𝕋 => ∑ i, ⟪fderiv ℝ (homExt B) η (e i), e i⟫
    let W := fun η : 𝕋 => L * ⟪(η : 𝔽), j⟫ - k * ⟪B η, j⟫ +
      ⟪(η : 𝔽), j⟫ * (D * ⟪(η : 𝔽), B η⟫ - 3 * k * T η) +
      t * ⟪(η : 𝔽), j⟫ * ⟪(η : 𝔽), V η⟫
    let N := ∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ
    let E := ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ
    let G := ∫ η : 𝕋, ‖V η‖ ^ 2 ∂σ
    (∫ η, W η ^ 2 ∂σ) ≤ (3.13 * (L ^ 2 / 6) + 50.2 * N + 54.45 * (E + 0.6 * G)) * ‖j‖ ^ 2 ∧
      (∫ η, W η ∂σ) ^ 2 ≤ (9 * N + 8.76 * (E + 0.6 * G)) * ‖j‖ ^ 2 := by
  intro e T W N E G
  let F := ∫ η : 𝕋, B η ∂σ
  let J := fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ)
  let A := fun η : 𝕋 => L * J η + D * J η * ⟪(η : 𝔽), F⟫
  let R := fun η : 𝕋 => (-k) * ⟪B η, j⟫
  let C := fun η : 𝕋 => J η * (D * (⟪(η : 𝔽), B η⟫ - ⟪(η : 𝔽), F⟫) - 3 * k * T η)
  let H := fun η : 𝕋 => t * J η * ⟪(η : 𝔽), V η⟫
  have hw : W = fun η => A η + R η + C η + H η := by
    funext η
    unfold W A R C H J
    ring
  have cb := continuous_sphere_restrict hB.continuousOn
  have cj : Continuous J := continuous_subtype_val.inner continuous_const
  have ca : Continuous A := (continuous_const.mul cj).add
    ((continuous_const.mul cj).mul (continuous_subtype_val.inner continuous_const))
  have cr : Continuous R := continuous_const.mul (cb.inner continuous_const)
  have ch : Continuous H := (continuous_const.mul cj).mul (continuous_subtype_val.inner hV)
  obtain ⟨ha, hr, har⟩ := self_xy_one_low j cb L hk hk' hd hd'
  obtain ⟨cc, hc, mc⟩ := self_xy_one_high hB j hk hk' hd hd' hu hu'
  obtain ⟨hh, mh⟩ := self_xy_one_last j hV ht
  have hn : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have he : 0 ≤ E := integral_nonneg fun _ => gradNormSq_nonneg _ _
  have hg : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  rw [hw]
  refine ⟨self_xy_one_triangle ca cr cc ch ‖j‖ (L ^ 2 / 6) N E G hn he hg ha hr hc hh, ?_⟩
  have cc' : Continuous C := cc
  have iar : Integrable (fun η => A η + R η) σ :=
    integrable_sphere_of_continuous 5 _ (ca.add cr)
  have iarc : Integrable (fun η => A η + R η + C η) σ :=
    integrable_sphere_of_continuous 5 _ ((ca.add cr).add cc')
  rw [integral_add iarc (integrable_sphere_of_continuous 5 H ch),
    integral_add iar (integrable_sphere_of_continuous 5 C cc')]
  exact self_xy_one_slice_avg hn he hg har mc mh

end HarmonicMap
