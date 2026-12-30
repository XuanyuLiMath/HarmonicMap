module

public import HarmonicMap.SixSphere.SelfTrialCurrent
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfTrialSplit
import HarmonicMap.Sphere.Measure

/-!
# Angular shift in the cylindrical trial

III.2A.4, `main.tex` lines 10745–10771 and 10783–10791. On each slice,
the shifted current of the displacement equals the ambient current with
the contribution of the seventh coordinate restored.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The current term in the angular trial on any slice, including the poles. -/
theorem self_trial_shift {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (h₀ : T (e (Fin.last 6)) = 0) (hT : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) :
    let F := fun w => B (r • w) + z • e (Fin.last 6)
    let p := fun w => WithLp.toLp 2 (fun i : Fin 6 => (⟪u (F w), f i.castSucc⟫ : ℝ))
    let R := currentPairing (d := 6) u (fun x => T x) T
    let y := fun η => (⟪u (F η), f (Fin.last 6)⟫ : ℝ)
    let b := fun η => p η - η
    (∫ η : 𝕋, R (F η) - 5 + 5 * y η ^ 2 ∂σ) =
      ∫ η : 𝕋, ⟪b η, currentOperator b η - (5 : ℝ) • b η⟫ ∂σ := by
  intro F p R y b
  obtain ⟨hU, hs⟩ := self_angular_smooth hu B _ h (e.norm_eq_one _) r z hr
  obtain ⟨_, P, _, _, hP, _, _, _, hn⟩ := self_angular_coordinates f
  obtain ⟨hc, hy, -⟩ := self_trial_split hU P _ hn
  have he : (fun η => P (u (F η))) = p := funext fun η => PiLp.ext (hP (u (F η)))
  have hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ := by
    rw [← he]
    exact hc
  have hunit (η : 𝔽) (hη : η ∈ sphere 0 1) : ‖p η‖ ^ 2 + y η ^ 2 = 1 := by
    have hu' : ‖u (F η)‖ = 1 := (hs η hη).2.1
    rw [← he]
    exact (hn (u (F η))).symm.trans (by rw [hu', one_pow])
  have hi : ContDiffOn ℝ ∞ (homExt (fun η : 𝔽 => η)) {0}ᶜ :=
    contDiffOn_homExt_clm (d := 5) (ContinuousLinearMap.id ℝ 𝔽)
  have hb : ContDiffOn ℝ ∞ (homExt b) {0}ᶜ := hp.sub hi
  have iB : Integrable (fun η : 𝕋 => ⟪b η, currentOperator b η - (5 : ℝ) • b η⟫) σ := by
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact (self_angular_current hb hb).1.sub' ((integrable_sphere_of_continuous 5 _
      ((continuous_sphere_restrict hb.continuousOn).norm.pow 2)).const_mul 5)
  have iP := (self_angular_current hp hp).1
  have i5 : Integrable (fun _ : 𝕋 => (5 : ℝ)) σ := integrable_const _
  have iY : Integrable (fun η : 𝕋 => 5 * y η ^ 2) σ :=
    (integrable_sphere_of_continuous 5 _
      ((continuous_sphere_restrict hy.continuousOn).pow 2)).const_mul 5
  have hR (η : 𝕋) : R (F η) - 5 + 5 * y η ^ 2 =
      ⟪p η, currentOperator p η⟫ - 5 + 5 * y η ^ 2 := by
    have hη : R (F η) = ⟪p η, currentOperator p η⟫ :=
      self_trial_current hu e f T h₀ hT B hB h r z hr η.2
    rw [hη]
  have hshift : (∫ η, ⟪p η, currentOperator p η⟫ ∂σ) - 5 =
      ∫ η, ⟪b η, currentOperator b η - (5 : ℝ) • b η⟫ - 5 * y η ^ 2 ∂σ :=
    self_angular_current_shift hp y hunit
  rw [integral_congr_ae (Filter.Eventually.of_forall hR), integral_add (iP.sub' i5) iY,
    integral_sub iP i5, integral_const, probReal_univ, one_smul, hshift,
    integral_sub iB iY, sub_add_cancel]

end HarmonicMap
