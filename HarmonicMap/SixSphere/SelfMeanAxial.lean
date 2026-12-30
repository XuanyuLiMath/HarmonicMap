module

public import HarmonicMap.SixSphere.SelfMeanGradient
public import HarmonicMap.SixSphere.SelfTargetWedge
import HarmonicMap.SixSphere.CurrentBrackets
import HarmonicMap.SixSphere.SelfTargetContinuous
import HarmonicMap.Link.ArrayLinear
import Mathlib.Tactic.Ring

/-!
# Axial current of the weak correction

III.2B.1, `main.tex` lines 10918–10934. Interchange the derivative
in the rotation pairing. Only the quadratic profile contributes.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The term H(C,𝒴) for the weak mean correction. -/
theorem self_mean_axial {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (h K : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let w := fun ξ => h + (z ξ ^ 2 - 1 / 7) * K
    let Y := fun ξ => w ξ • b
    let F := conformalField u a
    let J := fun ξ => ⟪u ξ, T ξ⟫ * ⟪F ξ, b⟫ - ⟪u ξ, b⟫ * ⟪F ξ, T ξ⟫
    reducedBilin (d := 6) 6 (hShift 6) u 0 T Y 0 =
      2 * 2.25 * K * ∫ ξ : 𝕊, z ξ * J ξ ∂μ := by
  intro z w Y F J
  let ψ := fun t : ℝ => h + (t ^ 2 - 1 / 7) * K
  let V := fun x => w x • T x
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_const.add (((contDiff_id.pow 2).sub contDiff_const).mul contDiff_const)
  have hd (t : ℝ) : deriv ψ t = 2 * t * K := by
    have he := (hasDerivAt_const t h).add
      ((((hasDerivAt_id' t).pow 2).sub (hasDerivAt_const t (1 / 7 : ℝ))).mul
        (hasDerivAt_const t K))
    rw [show deriv ψ t = _ from he.deriv]
    norm_num
  have hw := (self_mean_gradient a ha h K).1
  have hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ := hw.smul (contDiffOn_homExt_clm T)
  have hY : ContDiffOn ℝ ∞ (homExt Y) {0}ᶜ := hw.smul contDiffOn_const
  have hj := integral_wedgePairing_comm hu hharm (f := fun _ => b) contDiffOn_const hV
  have hj' (ξ : 𝕊) : wedgePairing u V (fun _ => b) ξ = 0 := by
    simp [wedgePairing, conformalField_const]
  simp only [hj', integral_zero] at hj
  have he (ξ : 𝕊) : wedgePairing u (fun _ => b) V ξ =
      currentPairing u Y T ξ - 2 * K * (z ξ * J ξ) := by
    refine (self_target_wedge hu a b T ψ hψ ξ.property).trans ?_
    dsimp only
    rw [hd]
    have hY' : currentPairing u Y T ξ = w ξ * currentPairing u (fun _ => b) T ξ := by
      simp only [Y, currentPairing, real_inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hY']
    unfold J ψ w z F
    ring
  have hi := integrable_currentPairing hu.contDiffOn hY T
  have cz : Continuous (fun ξ : 𝕊 => z ξ) := continuous_subtype_val.inner continuous_const
  have cj : Continuous (fun ξ : 𝕊 => J ξ) := (self_target_continuous hu a b T).1
  have iJ : Integrable (fun ξ : 𝕊 => 2 * K * (z ξ * J ξ)) μ :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (cz.mul cj))
  simp_rw [he] at hj
  rw [integral_sub hi iJ, integral_const_mul] at hj
  have hr := reducedBilin_conformal hu hharm 6 (hShift 6)
    hY T 0 (EuclideanSpace.basisFun (Fin 7) ℝ)
  simp only [zero_apply, inner_zero_right, zero_mul, Finset.sum_const_zero, add_zero] at hr
  refine hr.trans ?_
  rw [sub_eq_zero.mp hj, show hShift 6 - (6 : ℕ) + 2 = (2.25 : ℝ) by norm_num [hShift]]
  ring

end HarmonicMap
