module

public import HarmonicMap.Link.Array
import HarmonicMap.SixSphere.CurrentBrackets
import Mathlib.Tactic.Ring

/-!
# A target rotation with a height-dependent weight

III.2A.2, `main.tex` lines 10572–10599. The product rule splits the
weighted current into a linear pairing and a derivative of the weight.
The latter contracts against the tangential gradient of the height.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem target_wedge_height {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a w : 𝔼) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    ⟪conformalField u a ξ, w⟫ =
      ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, w⟫ *
        fderiv ℝ (homExt fun x => (⟪x, a⟫ : ℝ)) ξ (EuclideanSpace.single i 1) := by
  have hw : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 => w) {0}ᶜ := contDiffOn_const
  have h0 (v : 𝔼) : conformalField (fun _ : 𝔼 => w) v ξ = 0 := by
    have he : homExt (fun _ : 𝔼 => w) = fun _ => w := rfl
    simp [conformalField, he]
  have hg : ContDiffOn ℝ ∞ (homExt fun x => (⟪u x, w⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ contDiffOn_const
  have h := gradInner_homExt_inner_right hg a hξ
  rw [gradInner_eq_sum_single (d := 6)] at h
  simpa only [fderiv_homExt_inner hu.contDiffOn hw hξ, h0, inner_zero_right, add_zero]
    using h.symm

/-- The pointwise splitting of the current paired with a weighted target rotation. -/
theorem self_target_wedge {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (a b : 𝔼)
    (T : 𝔼 →L[ℝ] 𝔼) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let y := (⟪u ξ, b⟫ : ℝ)
    let τ := (⟪u ξ, T ξ⟫ : ℝ)
    wedgePairing u (fun _ => b) (fun x => ψ (z x) • T x) ξ =
      ψ (z ξ) * currentPairing u (fun _ => b) T ξ +
        deriv ψ (z ξ) * (y * ⟪conformalField u a ξ, T ξ⟫ -
          τ * ⟪conformalField u a ξ, b⟫) := by
  intro z y τ
  have hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have dz := hasFDerivAt_homExt_sphere (d := 6) hz hξ
  have dψ := (hψ.differentiable (by simp) (homExt z ξ)).hasDerivAt.comp_hasFDerivAt ξ dz
  have dT := hasFDerivAt_homExt_sphere (d := 6) (contDiffOn_homExt_clm T) hξ
  have hd (v : 𝔼) : conformalField (fun x => ψ (z x) • T x) v ξ =
      ψ (z ξ) • conformalField (fun x => T x) v ξ +
        (deriv ψ (z ξ) * fderiv ℝ (homExt z) ξ v) • T ξ := by
    refine (congrArg (fun L => L v) (dψ.smul dT).fderiv).trans ?_
    simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      homExt_apply_sphere (d := 6) _ hξ, smul_eq_mul, conformalField]
  rw [← wedgePairing_clm hu.contDiffOn _ T hξ, target_wedge_height hu a (T ξ) hξ,
    target_wedge_height hu a b hξ]
  simp only [wedgePairing, hd, inner_add_right, real_inner_smul_right, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [z, y, τ]
  ring

end HarmonicMap
