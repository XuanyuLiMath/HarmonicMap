module

public import HarmonicMap.SixSphere.SelfCylinderEnergy
public import HarmonicMap.Sphere.Measure
import HarmonicMap.Sphere.Parseval
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.Linarith

/-!
# The angular gap in the cost of the strong correction

III.2B.2, `main.tex` lines 11034–11038. Center the target height on
each angular five-sphere and compare the two Parseval sums. The trace
formula transfers the resulting Dirichlet energy to the original sphere.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem jc_angular_gap {Y : 𝔽 → ℝ} (hY : ContDiffOn ℝ ∞ (homExt Y) {0}ᶜ) :
    let m := ∫ η : 𝕋, Y η ∂σ
    5 * (∫ η : 𝕋, (Y η - m) ^ 2 ∂σ) ≤ ∫ η : 𝕋, gradNormSq (homExt Y) η ∂σ := by
  intro m
  let g := fun η => Y η - m
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := hY.sub contDiffOn_const
  have h₀ : (∫ η : 𝕋, g η ∂σ) = 0 := by
    have hi := integrable_sphere_of_continuous 5 _ (continuous_sphere_restrict hY.continuousOn)
    unfold g
    rw [integral_sub hi (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self m
  have hs : 5 * (∫ η : 𝕋, ‖g η‖ ^ 2 ∂σ) ≤ ∫ η : 𝕋, gradNormSq (homExt g) η ∂σ := by
    refine hasSum_le ?_ ((sphere_l2_parseval 5 g hg).mul_left 5) (sphere_dirichlet_parseval 5 g hg)
    rintro (_ | j)
    · simp [harmonicComponentSq_zero_eq_zero 5 g hg h₀]
    · refine mul_le_mul_of_nonneg_right ?_ (harmonicComponentSq_nonneg 5 (j + 1) g)
      unfold sphericalEigenvalue
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ)]
  have hd (η : 𝔽) : gradNormSq (homExt g) η = gradNormSq (homExt Y) η := by
    rw [show homExt g = fun w => homExt Y w - m from rfl]
    simp only [gradNormSq, fderiv_sub_const]
  simp only [hd, Real.norm_eq_abs, sq_abs] at hs
  exact hs

private theorem jc_angular_trace (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (w : 𝔽) (hw : ‖w‖ = 1) (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1)
    (D : 𝔼 →L[ℝ] ℝ) (hd : D (B (r • w) + z • e (Fin.last 6)) = 0) :
    let d := EuclideanSpace.basisFun (Fin 6) ℝ
    (∑ i, ‖D (B (r • (d i - (⟪w, d i⟫ : ℝ) • w)))‖ ^ 2) =
      (1 - z ^ 2) * (∑ i, ‖D (e i)‖ ^ 2) - ‖D (e (Fin.last 6))‖ ^ 2 := by
  have h := self_cylinder_trace e B hB w hw r z hr (D.smulRight (e (Fin.last 6)))
    (by rw [ContinuousLinearMap.smulRight_apply, hd, zero_smul])
  simpa only [ContinuousLinearMap.smulRight_apply, norm_smul, e.norm_eq_one, mul_one] using h

/-- The pointwise trace identity used in (JC) and in the weak diagonal (4C.2). -/
theorem self_jc_angular_energy {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (B : 𝔽 →ₗᵢ[ℝ] 𝔼)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) (b : 𝔼) (η : 𝕋) :
    let a := e (Fin.last 6)
    let F := fun w => B (r • w) + z • a
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    gradNormSq (homExt (fun w => y (F w))) η =
      (1 - z ^ 2) * gradNormSq (homExt y) (F η) - (⟪conformalField u a (F η), b⟫ : ℝ) ^ 2 := by
  intro a F y
  let U := fun w => u (F w)
  let Y := fun w => y (F w)
  obtain ⟨hU, hs⟩ := self_angular_smooth hu B a h (e.norm_eq_one _) r z hr
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  let w := (η : 𝔽)
  let d := EuclideanSpace.basisFun (Fin 6) ℝ
  let D := fderiv ℝ (homExt y) (F w)
  obtain ⟨hF, -, dU⟩ := hs w η.2
  have hd : D (F w) = 0 :=
    fderiv_homExt_apply_self_eq_zero hy (ne_of_mem_sphere hF one_ne_zero)
  have dy (v : 𝔼) : D v = ⟪fderiv ℝ (homExt u) (F w) v, b⟫ := by
    have h₁ := hasFDerivAt_homExt_sphere hu.contDiffOn hF
    refine (congrArg (fun L => L v) (h₁.inner ℝ (hasFDerivAt_const b (F w))).fderiv).trans ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      zero_apply, inner_zero_right, zero_add]
    rfl
  have dY (v : 𝔽) : fderiv ℝ (homExt Y) w v =
      D (B (r • (v - (⟪w, v⟫ : ℝ) • w))) := by
    have h₁ := hasFDerivAt_homExt_sphere (d := 5) hU η.2
    have h₂ : fderiv ℝ (homExt Y) w v = ⟪fderiv ℝ (homExt U) w v, b⟫ := by
      refine (congrArg (fun L => L v) (h₁.inner ℝ (hasFDerivAt_const b w)).fderiv).trans ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, zero_apply, inner_zero_right, zero_add]
      rfl
    rw [h₂, dy]
    exact congrArg (fun x => (⟪x, b⟫ : ℝ)) (dU v)
  have h₁ : gradNormSq (homExt Y) w =
      ∑ i, ‖D (B (r • (d i - (⟪w, d i⟫ : ℝ) • w)))‖ ^ 2 := by
    refine (sum_normSq_apply_orthonormalBasis (stdOrthonormalBasis ℝ 𝔽) d
      (fderiv ℝ (homExt Y) w)).trans ?_
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v => ‖v‖ ^ 2) (dY (d i))
  have h₂ : (∑ i, ‖D (e i)‖ ^ 2) = gradNormSq (homExt y) (F w) :=
    sum_normSq_apply_orthonormalBasis e (stdOrthonormalBasis ℝ 𝔼) D
  have h₃ : ‖D a‖ ^ 2 = (⟪conformalField u a (F w), b⟫ : ℝ) ^ 2 := by
    rw [dy, Real.norm_eq_abs, sq_abs, conformalField]
  change gradNormSq (homExt Y) w =
    (1 - z ^ 2) * gradNormSq (homExt y) (F w) - (⟪conformalField u a (F w), b⟫ : ℝ) ^ 2
  rw [← h₂, ← h₃]
  exact h₁.trans (jc_angular_trace e B hB w (mem_sphere_zero_iff_norm.mp η.2) r z hr D hd)

/-- Angular Poincaré inequality for the target height on every slice, including the poles. -/
theorem self_jc_angular {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (B : 𝔽 →ₗᵢ[ℝ] 𝔼)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) (b : 𝔼) :
    let a := e (Fin.last 6)
    let F := fun w => B (r • w) + z • a
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let m := ∫ η : 𝕋, y (F η) ∂σ
    5 * (∫ η : 𝕋, (y (F η) - m) ^ 2 ∂σ) ≤ ∫ η : 𝕋,
      (1 - z ^ 2) * gradNormSq (homExt y) (F η) - (⟪conformalField u a (F η), b⟫ : ℝ) ^ 2 ∂σ := by
  intro a F y m
  let U := fun w => u (F w)
  let Y := fun w => y (F w)
  obtain ⟨hU, -⟩ := self_angular_smooth hu B a h (e.norm_eq_one _) r z hr
  have hY : ContDiffOn ℝ ∞ (homExt Y) {0}ᶜ := hU.inner ℝ contDiffOn_const
  refine (jc_angular_gap hY).trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun η => ?_))
  exact self_jc_angular_energy hu e B hB h r z hr b η

end HarmonicMap
