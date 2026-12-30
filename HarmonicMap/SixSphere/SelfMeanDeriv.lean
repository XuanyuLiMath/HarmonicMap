module

public import HarmonicMap.SixSphere.SelfMeanGradient
import HarmonicMap.SixSphere.SelfMeanProjection
import Mathlib.Tactic.Ring

/-!
# Derivatives of the prescribed weak mean field

III.2B.1, `main.tex` lines 10884–10924. The centered quadratic gives the
degree-two Laplacian term. Its derivative contracts the link differential
against the axial direction.
-/

open Metric
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- The Laplacian and differential pairing used in the mixed entries of (XY). -/
theorem self_mean_deriv {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a b : 𝔼) (ha : ‖a‖ = 1) (h K : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let q := fun ξ => z ξ ^ 2 - 1 / 7
    let w := fun ξ => h + q ξ * K
    let W := fun ξ => w ξ • b
    ContDiffOn ℝ ∞ (homExt W) {0}ᶜ ∧ ∀ ξ ∈ sphere (0 : 𝔼) 1,
      -Δ (homExt W) ξ = (14 * q ξ * K) • b ∧
        gradInner (homExt u) (homExt W) ξ = 2 * z ξ * K * ⟪conformalField u a ξ, b⟫ := by
  intro z q w W
  have hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ := (self_mean_gradient a ha h K).1
  refine ⟨hw.smul contDiffOn_const, fun ξ hξ => ⟨?_, ?_⟩⟩
  · have hΔ : Δ (homExt W) ξ = (-14 * K * q ξ) • b :=
      self_mean_projection_laplacian a b ha h K hξ
    rw [hΔ, ← neg_smul, show -(-14 * K * q ξ) = 14 * q ξ * K by ring]
  · let y := fun x => (⟪u x, b⟫ : ℝ)
    have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
    have dy (v : 𝔼) : fderiv ℝ (homExt y) ξ v = ⟪fderiv ℝ (homExt u) ξ v, b⟫ := by
      have hd := hasFDerivAt_homExt_sphere hu.contDiffOn hξ
      refine (congrArg (fun D => D v) (hd.inner ℝ (hasFDerivAt_const b ξ)).fderiv).trans ?_
      simp
    have dw (v : 𝔼) : fderiv ℝ (homExt w) ξ v =
        2 * K * z ξ * fderiv ℝ (homExt z) ξ v := ((self_mean_gradient a ha h K).2 ξ hξ).1 v
    have dW (v : 𝔼) : fderiv ℝ (homExt W) ξ v = fderiv ℝ (homExt w) ξ v • b :=
      congrArg (fun D => D v) ((hasFDerivAt_homExt_sphere hw hξ).smul_const b).fderiv
    rw [conformalField, ← dy, ← gradInner_homExt_inner_right hy a hξ]
    simp only [gradInner, dW, dw, dy, real_inner_smul_right, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum, z]
    exact Finset.sum_congr rfl fun i _ => by ring

end HarmonicMap
