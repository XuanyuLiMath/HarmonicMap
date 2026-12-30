module

public import HarmonicMap.SixSphere.SelfTrialAngular
public import HarmonicMap.SixSphere.SelfTrialShift
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfTrialSplit
import HarmonicMap.Link.Hessian

/-!
# Averaging the energy and current in (W7)

III.2A.3–4, `main.tex` lines 10712–10734 and 10753–10791. On each
angular slice replace the two shifted terms by their displacement
formulas, keeping the rest of the integrand unchanged.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem trial_average_sum (D E J E' J' : 𝕋 → ℝ) (A lam : ℝ)
    (iE : Integrable E σ) (iJ : Integrable J σ)
    (iE' : Integrable E' σ) (iJ' : Integrable J' σ)
    (hE : (∫ η, E η ∂σ) = ∫ η, E' η ∂σ) (hJ : (∫ η, J η ∂σ) = ∫ η, J' η ∂σ)
    (hD : Integrable (fun η => D η + A * E η + lam * J η) σ) :
    (∫ η, D η + A * E η + lam * J η ∂σ) = ∫ η, D η + A * E' η + lam * J' η ∂σ := by
  have iDE : Integrable (fun η => D η + A * E η) σ :=
    (hD.sub' (iJ.const_mul lam)).congr
      (Filter.Eventually.of_forall fun η => add_sub_cancel_right _ _)
  have iD : Integrable D σ :=
    (iDE.sub' (iE.const_mul A)).congr
      (Filter.Eventually.of_forall fun η => add_sub_cancel_right _ _)
  have iDE' : Integrable (fun η => D η + A * E' η) σ := iD.add (iE'.const_mul A)
  rw [integral_add iDE (iJ.const_mul lam), integral_add iDE' (iJ'.const_mul lam),
    integral_add iD (iE.const_mul A), integral_add iD (iE'.const_mul A)]
  simp only [integral_const_mul, hE, hJ]

/-- Both angular substitutions in a single integral, assuming integrability
of the original expression on the slice. -/
theorem self_trial_average {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (h₀ : T (e (Fin.last 6)) = 0) (hT : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc)
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) (A lam : ℝ) (D : 𝔽 → ℝ) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let F := fun w => B (r • w) + z • a
    let p := fun w => WithLp.toLp 2 (fun i : Fin 6 => (⟪u (F w), f i.castSucc⟫ : ℝ))
    let q := fun w => p w - w
    let y := fun w => (⟪u (F w), b⟫ : ℝ)
    let G := fun w => ‖conformalField u a (F w)‖ ^ 2
    let R := currentPairing (d := 6) u (fun x => T x) T
    Integrable (fun η : 𝕋 => D η + A * ((1 - z ^ 2) * gradNormSq (homExt u) (F η) - G η - 5)
      + lam * (R (F η) - 5 + 5 * y η ^ 2)) σ →
    (∫ η : 𝕋, D η + A * ((1 - z ^ 2) * gradNormSq (homExt u) (F η) - G η - 5)
      + lam * (R (F η) - 5 + 5 * y η ^ 2) ∂σ) =
      ∫ η : 𝕋, D η + A * (gradNormSq (homExt q) η - 5 * ‖q η‖ ^ 2 +
        gradNormSq (homExt y) η - 5 * y η ^ 2) +
        lam * ⟪q η, currentOperator q η - (5 : ℝ) • q η⟫ ∂σ := by
  intro B a b F p q y G R hD
  let E := fun η : 𝕋 => (1 - z ^ 2) * gradNormSq (homExt u) (F η) - G η - 5
  let J := fun η : 𝕋 => R (F η) - 5 + 5 * y η ^ 2
  let E' := fun η : 𝕋 => gradNormSq (homExt q) η - 5 * ‖q η‖ ^ 2 +
    gradNormSq (homExt y) η - 5 * y η ^ 2
  let J' := fun η : 𝕋 => ⟪q η, currentOperator q η - (5 : ℝ) • q η⟫
  obtain ⟨L, hL, ha, -⟩ := self_angular_frame e
  have hF : F = fun w => L (r • w) + z • a := by
    funext w
    rw [hL]
  let U := fun w => u (F w)
  have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ := by
    unfold U
    rw [hF]
    exact (self_angular_smooth hu L a ha (e.norm_eq_one _) r z hr).1
  obtain ⟨_, P, _, _, hP, _, _, _, hn⟩ := self_angular_coordinates f
  obtain ⟨hc, hy, -⟩ := self_trial_split hU P b hn
  have hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ := by
    have he : (fun w => P (U w)) = p := funext fun w => PiLp.ext (hP (U w))
    rw [← he]
    exact hc
  have hq : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ :=
    hp.sub (contDiffOn_homExt_clm (d := 5) (ContinuousLinearMap.id ℝ 𝔽))
  have iY : Integrable (fun η : 𝕋 => 5 * y η ^ 2) σ :=
    (integrable_sphere_of_continuous 5 _
      ((continuous_sphere_restrict hy.continuousOn).pow 2)).const_mul 5
  have iQ : Integrable (fun η : 𝕋 => 5 * ‖q η‖ ^ 2) σ :=
    (integrable_sphere_of_continuous 5 _
      ((continuous_sphere_restrict hq.continuousOn).norm.pow 2)).const_mul 5
  have i5 : Integrable (fun _ : 𝕋 => (5 : ℝ)) σ := integrable_const _
  have iE : Integrable E σ := by
    have hu' := integrable_sphere_of_continuousOn 5 _ (continuousOn_gradNormSq hU)
    refine (hu'.sub' i5).congr (Filter.Eventually.of_forall fun η => ?_)
    change gradNormSq (homExt U) η - 5 = E η
    unfold E G U
    rw [hF]
    exact congrArg (· - 5) (self_cylinder_energy hu e L hL ha r z hr η η.2)
  have iJ : Integrable J σ := by
    have hR (η : 𝕋) : R (F η) = ⟪p η, currentOperator p η⟫ := by
      unfold p
      rw [hF]
      exact self_trial_current hu e f T h₀ hT L hL ha r z hr η.2
    unfold J
    simp_rw [hR]
    exact ((self_angular_current hp hp).1.sub i5).add iY
  have iE' : Integrable E' σ := by
    have iq := integrable_sphere_of_continuousOn 5 _ (continuousOn_gradNormSq hq)
    have iy := integrable_sphere_of_continuousOn 5 _ (continuousOn_gradNormSq hy)
    exact ((iq.sub iQ).add iy).sub iY
  have iJ' : Integrable J' σ := by
    simp only [J', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact (self_angular_current hq hq).1.sub' iQ
  have hJ : (∫ η, J η ∂σ) = ∫ η, J' η ∂σ := by
    unfold J J' q p y
    rw [hF]
    exact self_trial_shift hu e f T h₀ hT L hL ha r z hr
  exact trial_average_sum (fun η => D η) E J E' J' A lam iE iJ iE' iJ'
    (self_trial_angular hu e f r z hr) hJ hD

end HarmonicMap
