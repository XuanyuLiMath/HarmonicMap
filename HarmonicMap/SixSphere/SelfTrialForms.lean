module

public import HarmonicMap.SixSphere.SelfTrialScalarCurrent
public import HarmonicMap.SixSphere.SelfTrialEnergy
public import HarmonicMap.SixSphere.SelfTrialRotation

/-!
# Two rotation forms for the cylindrical trial

III.2A.4, `main.tex` lines 10737–10771. Express both forms in terms
of a common scalar integral and the shifted energy of the profile.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Ambient formulas for H(Y_v) and H((Y_v)₇). -/
theorem self_trial_forms {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b : 𝔼) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0)
    (hn : ∀ x, ‖T x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, a⟫ ^ 2) (ho : ∀ x, ⟪T x, b⟫ = (0 : ℝ))
    (b₀ : ℝ) :
    let z := fun ξ => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let v := fun ξ => k ξ • T ξ
    let R := currentPairing (d := 6) u (fun x => T x) T
    let D := fun ξ => 5.25 * k ξ ^ 2 - 4 * b₀ * z ξ ^ 2 * k ξ +
      4 * b₀ ^ 2 * z ξ ^ 2 * (1 - z ξ ^ 2)
    let Q := fun ξ => D ξ * τ ξ ^ 2 + k ξ ^ 2 * (‖T.adjoint (u ξ)‖ ^ 2 - R ξ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let J := fun ξ => (1 - z ξ ^ 2) * D ξ
    let V := arrayColumn (d := 6) u v 0 b
    let h := hShift 6
    Integrable (fun ξ : 𝕊 => Q ξ) μ ∧
      reducedTrace (d := 6) 6 h u v 0 =
        (∫ ξ : 𝕊, J ξ + 6 * k ξ ^ 2 ∂μ) + 5 * ∫ ξ : 𝕊, Q ξ ∂μ ∧
      shiftedJacobiForm h u V =
        (∫ ξ : 𝕊, Q ξ ∂μ) + ∫ ξ : 𝕊, y ξ ^ 2 * (J ξ + 6 * k ξ ^ 2) ∂μ := by
  intro z k τ v R D Q y J V h
  have hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ := (self_trial_gradient a ha b₀).1
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ := hk.smul (contDiffOn_homExt_clm T)
  have hV (ξ : 𝔼) : ⟪v ξ, b⟫ = (0 : ℝ) := by rw [show v ξ = k ξ • T ξ from rfl,
    real_inner_smul_left, ho, mul_zero]
  have hr := self_trial_rotation hu hharm hv b hb hV h
  have hE (ξ : 𝕊) : gradNormSq (homExt v) ξ + h * ‖v ξ‖ ^ 2 = J ξ + 6 * k ξ ^ 2 :=
    self_trial_energy a ha T hT hn b₀ ξ.property
  obtain ⟨hi, hQ⟩ := self_trial_scalar_current hu hharm a ha T hT b₀
  change scalarJacobiForm h u (fun ξ => ⟪u ξ, v ξ⟫) = ∫ ξ : 𝕊, Q ξ ∂μ at hQ
  refine ⟨hi, ?_⟩
  simpa only [hE, hQ] using hr

end HarmonicMap
