module

public import HarmonicMap.SixSphere.SelfTargetIntegral
public import HarmonicMap.SixSphere.SelfTargetWedge
public import HarmonicMap.SixSphere.SelfTargetProduct
public import HarmonicMap.SixSphere.SelfTargetGreen
import Mathlib.Tactic.Ring

/-!
# The smooth target rotation identity

III.2A.2, `main.tex` lines 10572–10599. Use a profile r³ w(z) and the
linear map taking the source angular frame into the target one. In
these ambient coordinates the factors J and L include one radius.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- (2A.2) for a smooth multiplier of r³, in ambient coordinates. -/
theorem self_target_profile {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b : 𝔼) (ha : ‖a‖ = 1)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0)
    (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let τ := fun x => (⟪u x, T x⟫ : ℝ)
    let y := fun x => (⟪u x, b⟫ : ℝ)
    let Y := fun x => (⟪conformalField u a x, b⟫ : ℝ)
    let J := fun x => τ x * Y x - y x * ⟪conformalField u a x, T x⟫
    let L := fun x => 2 * (1 - z x ^ 2) * ⟪conformalField u (T.adjoint (u x)) x, b⟫ +
      2 * z x * τ x * Y x - 5 * τ x * y x
    (∫ ξ : 𝕊, ((1 - z ξ ^ 2) * deriv w (z ξ) - 3 * z ξ * w (z ξ)) * J ξ +
      w (z ξ) * L ξ ∂μ) = 0 := by
  intro z τ y Y J L
  let ψ := fun t => (1 - t ^ 2) * w t
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_const.sub (contDiff_id.pow 2)).mul hw
  have dψ (t : ℝ) : deriv ψ t = (1 - t ^ 2) * deriv w t - 2 * t * w t := by
    have h := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).mul
      ((hw.differentiable (by simp) t).hasDerivAt)
    rw [show deriv ψ t = _ from h.deriv]
    norm_num
    ring
  let V := fun x => ψ (z x) • T x
  let W := fun x => (ψ (z x) * y x) • u x
  let g := fun x => z x * w (z x) * τ x * y x
  have hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have cT := contDiffOn_homExt_clm (d := 6) T
  have cy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have cτ : ContDiffOn ℝ ∞ (homExt τ) {0}ᶜ := hu.contDiffOn.inner ℝ cT
  have cV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ := (hψ.comp_contDiffOn hz).smul cT
  have cW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ :=
    ((hψ.comp_contDiffOn hz).mul cy).smul hu.contDiffOn
  have cg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ :=
    ((hz.mul (hw.comp_contDiffOn hz)).mul cτ).mul cy
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
    (self_target_integral hu hharm a b T cW cV cg)
  have hg := self_target_product hu a b ha T hT w hw ξ.property
  have hG := self_target_green hu a b T hT ψ hψ ξ.property
  have hv := self_target_wedge hu a b T ψ hψ ξ.property
  dsimp only at hg hG hv
  unfold W V g L J Y τ z y
  rw [hG, hv, real_inner_smul_right, real_inner_comm (u ξ) (T ξ),
    sub_eq_iff_eq_add.mp hg, dψ]
  unfold ψ
  ring

end HarmonicMap
