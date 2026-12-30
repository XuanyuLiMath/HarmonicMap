module

public import HarmonicMap.SixSphere.SelfCylParity
public import HarmonicMap.SixSphere.SelfOCFourMass
import HarmonicMap.SixSphere.SelfCylField
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full first angular mass of the odd link

III.3B.3 and III.6A.1 of `main.tex`, (DE5) and (FL3). The normalized
coordinate moments of the odd part give the matrix for the first
angular projection. Its squared Frobenius norm counts all six rows.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem hr_full_point (g : Fin 6 → 𝔽 → ℝ)
    (hg : ∀ k, Continuous fun η : 𝕋 => g k η) :
    let A := Matrix.of (fun i j : Fin 6 => Real.sqrt 6 * ∫ η : 𝕋, g i η * (η : 𝔽) j ∂σ)
    (∑ k, ‖harmonicProj 5 1 (fun η : 𝕋 => g k η)‖ ^ 2) = ‖A‖ ^ 2 := by
  intro A
  let b := fun w : 𝔽 => WithLp.toLp 2 (fun i : Fin 6 => g i w)
  have cb : Continuous fun η : 𝕋 => b η :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).comp (continuous_pi hg)
  let M := Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋, g i η * (η : 𝔽) j ∂σ)
  have hp : degreePart 5 1 b =ᵐ[σ] fun η => Matrix.toEuclideanLin M (η : 𝔽) :=
    (self_angular_linear (b := b) cb).1
  have hm : ‖M‖ ^ 2 / 6 = ∑ k, ‖harmonicProj 5 1 (fun η : 𝕋 => g k η)‖ ^ 2 := by
    refine self_oc_four_mass M (V := fun k => harmonicProj 5 1 (fun η : 𝕋 => g k η)) fun k => ?_
    filter_upwards [hp] with η hη
    exact congrArg (fun v : 𝔽 => v k) hη
  have hM : M = Real.sqrt 6 • A := by
    ext i j
    simp only [M, A, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
  rw [← hm, hM, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  ring

/-- The total first angular mass equals the integrated squared norm of the moment matrix. -/
theorem self_hr_full_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let V := fun k i t => harmonicProj 5 i (fun η : 𝕋 => H k (Z t η))
    let A := fun t => Matrix.of (fun i j : Fin 6 =>
      Real.sqrt 6 * ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
    (∑ k, ∫ t, ‖V k 1 t‖ ^ 2 ∂ν) = ∫ t, ‖A t‖ ^ 2 ∂ν := by
  intro B a r Z ν y H V A
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hH (k : Fin 6) : ContDiffOn ℝ ∞ (homExt (H k)) {0}ᶜ :=
    (self_cyl_parity hu (f k.castSucc) a).2.1
  have hi (k : Fin 6) : Integrable (fun t => ‖V k 1 t‖ ^ 2) ν := by
    obtain ⟨_, _, _, _, hfield⟩ := self_cyl_field (hH k) e
    have hc : ContinuousOn (V k 1) (Icc (-1) 1) := (hfield 1).2.1
    exact self_pair_integrable a ha (hc.norm.pow 2)
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht
  refine hr_full_point (fun k w => H k (Z t w)) fun k => ?_
  obtain ⟨L, hL, h, -⟩ := self_angular_frame e
  have hr : r t ^ 2 + t ^ 2 = 1 := by
    unfold r
    rw [Real.sq_sqrt ht.le, sub_add_cancel]
  have hc := (self_cyl_smooth (hH k) L a h ha (r t) t hr).1
  rw [show ⇑L = B from funext hL] at hc
  exact continuous_sphere_restrict hc.continuousOn

end HarmonicMap
