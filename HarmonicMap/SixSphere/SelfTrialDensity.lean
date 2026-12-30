module

public import HarmonicMap.SixSphere.SelfTrialCylinder
public import HarmonicMap.SixSphere.SelfTrialContinuous
public import HarmonicMap.SixSphere.SelfTrialReference
public import HarmonicMap.SixSphere.SelfTrialCollect
public import HarmonicMap.SixSphere.SelfTargetContinuous
import Mathlib.Tactic.Ring

/-!
# The comparison difference as a single ambient density

III.2A.4, `main.tex` lines 10772–10818. The measure is still the normalized
measure of the original sphere. Both the angular displacement shift and
the current shift are applied later, inside the angular averages.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Subtraction of the comparison value and incorporation of the stress identity. -/
theorem self_trial_density {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e₇ b : 𝔼) (ha : ‖e₇‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (a d α : ℝ) :
    let F := conformalField u e₇
    let k := fun ξ : 𝔼 => 1 + 0.10 * ⟪ξ, e₇⟫ ^ 2
    let z := fun ξ => (⟪ξ, e₇⟫ : ℝ)
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let G := ∫ ξ : 𝕊, ‖F ξ‖ ^ 2 ∂μ
    let E := linkEnergy u
    let R := currentPairing (d := 6) u (fun ξ => T ξ) T
    let D := fun ξ => 5.25 * k ξ ^ 2 - 4 * 0.10 * z ξ ^ 2 * k ξ +
      4 * 0.10 ^ 2 * z ξ ^ 2 * (1 - z ξ ^ 2)
    let Q := fun ξ => D ξ * τ ξ ^ 2 + k ξ ^ 2 * (‖T.adjoint (u ξ)‖ ^ 2 - R ξ)
    let J := fun ξ => (1 - z ξ ^ 2) * D ξ
    let dk := fun ξ => 6 - 2 * 0.10 + 24 * 0.10 * z ξ ^ 2
    let Y := fun ξ => (⟪F ξ, b⟫ : ℝ)
    let L := fun ξ => 2 * (1 - z ξ ^ 2) * ⟪conformalField u (T.adjoint (u ξ)) ξ, b⟫ +
      2 * z ξ * τ ξ * Y ξ - 5 * τ ξ * y ξ
    let Λ := 5 - (9 / 4) * a / (1 + 0.10 / 4)
    let c := d ^ 2 / 11
    let C₀ := 4 * d ^ 2 - 2.25 * a ^ 2 - c
    let V₇ := d * (13.5 + 6 * Λ / 1.1)
    let r := fun ξ => Real.sqrt (1 - z ξ ^ 2)
    let A₀ := fun ξ => 5 / 4 * C₀ + 1.14 * (1 - 7 * z ξ ^ 2)
    let B₀ := fun ξ => 3 / 4 * C₀ + 2.25 * a ^ 2 - 2 * 1.14 + 1.14 * (1 - z ξ ^ 2)
    let C := fun ξ => B₀ ξ * ‖F ξ‖ ^ 2 +
      A₀ ξ * ((1 - z ξ ^ 2) * gradNormSq (homExt u) ξ - ‖F ξ‖ ^ 2 - 5)
    let N := fun ξ => 37.5 * k ξ - 4 * dk ξ
    let Φ := fun ξ => C ξ + c * (3 * gradNormSq (homExt y) ξ - 25 / 4 * y ξ ^ 2) +
      ((6 * J ξ - 14 * k ξ ^ 2 + 0.10 * (J ξ - 4 * k ξ ^ 2) + 22.5 * a * k ξ) -
        (J ξ + 6 * k ξ ^ 2 + 5 * Q ξ + 0.10 * (Q ξ + y ξ ^ 2 * (J ξ + 6 * k ξ ^ 2)) +
          4.5 * a * (k ξ * R ξ))) +
      2 * d * ((N ξ * τ ξ + a * (13.5 * τ ξ)) - (N ξ * r ξ + a * (13.5 * r ξ))) -
      α ^ 2 * ((5 + 26.25 * z ξ ^ 2) * y ξ ^ 2) -
      2 * α * (5 * (z ξ * (5.25 * k ξ + 2 * 0.10 * (1 - z ξ ^ 2)) * τ ξ * y ξ) -
        2.25 * a * 0.10 / (4 + 0.10) * (z ξ * L ξ))
    let S :=
      ((∫ ξ : 𝕊, J ξ + 6 * k ξ ^ 2 ∂μ) + 5 * (∫ ξ : 𝕊, Q ξ ∂μ) +
        0.10 * ((∫ ξ : 𝕊, Q ξ ∂μ) + ∫ ξ : 𝕊, y ξ ^ 2 * (J ξ + 6 * k ξ ^ 2) ∂μ) +
        4.5 * a * (∫ ξ : 𝕊, k ξ * R ξ ∂μ)) +
      (12.5 * d ^ 2 + 225 / 16 * a ^ 2) -
      (C₀ * (E - 25 / 4) + 2.25 * a ^ 2 * G) -
      c * (∫ ξ : 𝕊, 3 * gradNormSq (homExt y) ξ - 25 / 4 * y ξ ^ 2 ∂μ) -
      2 * d * ((∫ ξ : 𝕊, (37.5 * k ξ - 4 * dk ξ) * τ ξ ∂μ) +
        a * (13.5 * ∫ ξ : 𝕊, τ ξ ∂μ)) -
      α ^ 2 * (2 * V₇ / 7 - 1.75 - Λ ^ 2 * G / (1.1 * 2.25) -
        ∫ ξ : 𝕊, (5 + 26.25 * z ξ ^ 2) * y ξ ^ 2 ∂μ) +
      2 * α * (5 * (∫ ξ : 𝕊, z ξ * (5.25 * k ξ + 2 * 0.10 * (1 - z ξ ^ 2)) *
        τ ξ * y ξ ∂μ) - 2.25 * a * 0.10 / (4 + 0.10) * ∫ ξ : 𝕊, z ξ * L ξ ∂μ)
    let H := 12.5 * d ^ 2 - d * (75 * Real.pi / 256) * (27 * (1 + a) + 11 * 0.10 / 8) +
      13 - 2 * 0.10 / 7 + 25 * 0.10 ^ 2 / 21 + 22.5 * a * (1 + 0.10 / 7) +
      225 / 16 * a ^ 2 + 0.10 * (1 / 2 - 11 * 0.10 / 21 + 5 * 0.10 ^ 2 / 42)
    Integrable (fun ξ : 𝕊 => Φ ξ) μ ∧ H - S =
      (∫ ξ : 𝕊, Φ ξ ∂μ) + α ^ 2 * (2 * V₇ / 7 - 1.75 - Λ ^ 2 * G / (1.1 * 2.25)) := by
  intro F k z τ y G E R D Q J dk Y L Λ c C₀ V₇ r A₀ B₀ C N Φ S H
  obtain ⟨iC, hC⟩ := self_trial_cylinder hu hharm e₇ ha C₀ a 1.14 2.25
  have hH := self_trial_reference e₇ ha a d 0.10
  have cz : Continuous (fun ξ : 𝕊 => z ξ) := continuous_subtype_val.inner continuous_const
  have cs := (show Continuous fun ξ : 𝕊 => 1 - z ξ ^ 2 from continuous_const.sub (cz.pow 2))
  have cr : Continuous (fun ξ : 𝕊 => r ξ) := cs.sqrt
  have ck : Continuous (fun ξ : 𝕊 => k ξ) := continuous_const.add (continuous_const.mul (cz.pow 2))
  have cn : Continuous (fun ξ : 𝕊 => N ξ) :=
    (continuous_const.mul ck).sub (continuous_const.mul
      (continuous_const.add (continuous_const.mul (cz.pow 2))))
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cy : Continuous (fun ξ : 𝕊 => y ξ) := cu.inner continuous_const
  have ct : Continuous (fun ξ : 𝕊 => τ ξ) := cu.inner (T.continuous.comp continuous_subtype_val)
  have cR := self_trial_continuous hu T
  have cD : Continuous (fun ξ : 𝕊 => D ξ) :=
    ((continuous_const.mul (ck.pow 2)).sub ((continuous_const.mul (cz.pow 2)).mul ck)).add
      ((continuous_const.mul (cz.pow 2)).mul cs)
  have cJ : Continuous (fun ξ : 𝕊 => J ξ) := cs.mul cD
  have cQ : Continuous (fun ξ : 𝕊 => Q ξ) :=
    (cD.mul (ct.pow 2)).add ((ck.pow 2).mul (((T.adjoint.continuous.comp cu).norm.pow 2).sub cR))
  have cU : Continuous (fun ξ : 𝕊 => J ξ + 6 * k ξ ^ 2) := cJ.add (continuous_const.mul (ck.pow 2))
  have cW : Continuous (fun ξ : 𝕊 => 3 * gradNormSq (homExt y) ξ - 25 / 4 * y ξ ^ 2) :=
    (continuous_const.mul (self_trial_gradient_continuous hu b)).sub
      (continuous_const.mul (cy.pow 2))
  have cY : Continuous (fun ξ : 𝕊 =>
      z ξ * (5.25 * k ξ + 2 * 0.10 * (1 - z ξ ^ 2)) * τ ξ * y ξ) :=
    ((cz.mul ((continuous_const.mul ck).add (continuous_const.mul cs))).mul ct).mul cy
  have cZ : Continuous (fun ξ : 𝕊 => (5 + 26.25 * z ξ ^ 2) * y ξ ^ 2) :=
    (continuous_const.add (continuous_const.mul (cz.pow 2))).mul (cy.pow 2)
  have c₆ : Continuous (fun ξ : 𝕊 => 6 * J ξ - 14 * k ξ ^ 2) :=
    (continuous_const.mul cJ).sub (continuous_const.mul (ck.pow 2))
  have c₁ : Continuous (fun ξ : 𝕊 => J ξ - 4 * k ξ ^ 2) :=
    cJ.sub (continuous_const.mul (ck.pow 2))
  have cL : Continuous (fun ξ : 𝕊 => L ξ) := (self_target_continuous hu e₇ b T).2
  have I {g : 𝕊 → ℝ} (hg : Continuous g) : Integrable g μ :=
    integrable_sphere_of_continuous 6 _ hg
  obtain ⟨hi, hΦ⟩ := self_trial_collect a d c α iC (I cW) (I c₆) (I c₁) (I ck)
    (I cU) (I cQ) (I ((cy.pow 2).mul cU)) (I (ck.mul cR)) (I (cn.mul ct)) (I ct)
    (I (cn.mul cr)) (I cr) (I cZ) (I cY) (I (cz.mul cL))
  refine ⟨hi, ?_⟩
  change (∫ ξ : 𝕊, Φ ξ ∂μ) = _ at hΦ
  change H = (∫ ξ : 𝕊, 6 * J ξ - 14 * k ξ ^ 2 ∂μ) +
    0.10 * (∫ ξ : 𝕊, J ξ - 4 * k ξ ^ 2 ∂μ) + 22.5 * a * (∫ ξ : 𝕊, k ξ ∂μ) +
    (12.5 * d ^ 2 + 225 / 16 * a ^ 2) - 2 * d * ((∫ ξ : 𝕊, N ξ * r ξ ∂μ) +
      a * (13.5 * ∫ ξ : 𝕊, r ξ ∂μ)) at hH
  change C₀ * (E - 25 / 4) + 2.25 * a ^ 2 * G = _ at hC
  unfold S
  rw [hH, hΦ, hC]
  ring!

end HarmonicMap
