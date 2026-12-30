module

public import HarmonicMap.SixSphere.SelfXYTwoWeighted
public import HarmonicMap.SixSphere.SelfXYTwoFirst
public import HarmonicMap.SixSphere.SelfXYTwoField
import HarmonicMap.SixSphere.SelfModeTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The seventh-column angular norm estimate

III.4C.1, (XY2) of `main.tex`. The field B is the strong
displacement on one angular sphere. The trace is taken in
the angular variables. Its contraction with the position vector
is expressed using the rotation operator.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem xy_two_contract_ae (C : Fin 6 → 𝓛) (U : 𝔽 → 𝔽)
    (h : ∀ i, ⇑(C i) =ᵐ[σ] fun η => U η i) :
    ⇑(selfModeContract C) =ᵐ[σ] fun η => ⟪(η : 𝔽), U η⟫ := by
  have hm : ∀ᵐ η ∂σ, ∀ i, sphereMul 5 (EuclideanSpace.single i 1) (C i) η =
      ⟪(η : 𝔽), EuclideanSpace.single i 1⟫ * U η i := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [coeFn_sphereMul 5 (EuclideanSpace.single i 1) (C i), h i] with η ht hi
    rw [ht, hi]
  unfold selfModeContract
  filter_upwards [Lp.coeFn_finsetSum univ fun j =>
    sphereMul 5 (EuclideanSpace.single j 1) (C j), hm] with η hs he
  rw [hs, Finset.sum_apply, PiLp.inner_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [he, EuclideanSpace.inner_single_right, RCLike.inner_apply]
  simp only [conj_trivial, one_mul, mul_comm]

/-- Squared norm and first moment of the angular multiplier in (XY2). -/
theorem self_xy_two_unit {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    {D k : ℝ} (hk : 0 < k) (hu : 0 ≤ D / (3 * k)) (hu' : D / (3 * k) ≤ 2.27)
    {a : 𝔽} (ha : ‖a‖ = 1) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let F := ∫ η : 𝕋, B η ∂σ
    let T := fun η : 𝕋 => ∑ i, ⟪fderiv ℝ (homExt B) η (e i), e i⟫
    let Ψ := fun η : 𝕋 => D * (⟪(η : 𝔽), B η⟫ - ⟪(η : 𝔽), F⟫) - 3 * k * T η
    let E := ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ
    (∫ η : 𝕋, (⟪(η : 𝔽), a⟫ * Ψ η) ^ 2 ∂σ) ≤
      (3 * k) ^ 2 * 1.5 * E ∧
      (∫ η : 𝕋, ⟪(η : 𝔽), a⟫ * Ψ η ∂σ) ^ 2 ≤ (D - 18 * k) ^ 2 * (5 / 432) * E := by
  intro e F T Ψ E
  let u := D / (3 * k)
  let U := fun z => u • (B z - F) - currentOperator B z
  obtain ⟨C, hC, h₀, hc⟩ := self_xy_two_field hB u
  let f := (3 * k) • sphereMul 5 a (selfModeContract C)
  have hf : ⇑f =ᵐ[σ] fun η => ⟪(η : 𝔽), a⟫ * Ψ η := by
    filter_upwards [Lp.coeFn_smul (3 * k) (sphereMul 5 a (selfModeContract C)),
      coeFn_sphereMul 5 a (selfModeContract C), xy_two_contract_ae C U hC] with η h₁ h₂ h₃
    unfold f
    rw [h₁, Pi.smul_apply, h₂, h₃, smul_eq_mul]
    have he : T η = ⟪(η : 𝔽), currentOperator B η⟫ := self_mode_trace hB η
    have hd : 3 * k * u = D := mul_div_cancel₀ D (mul_ne_zero (by norm_num) hk.ne')
    unfold Ψ U
    rw [he, inner_sub_right, real_inner_smul_right, inner_sub_right, ← hd]
    ring
  constructor
  · have h := self_xy_two_weighted hB hu hu' ha C h₀ hc
    have hi := inner_eq_integral_of_aeeq f f hf hf
    simp only [← sq] at hi
    rw [← hi, real_inner_self_eq_norm_sq]
    unfold f
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · have h := (self_xy_two_linear a (selfModeContract C)).trans
      (mul_le_mul_of_nonneg_left (self_xy_two_first hB u C h₀ hc) (by positivity))
    rw [ha, one_pow] at h
    have hi : (∫ η : 𝕋, ⟪(η : 𝔽), a⟫ * Ψ η ∂σ) =
        3 * k * ∫ η : 𝕋, ⟪(η : 𝔽), a⟫ * selfModeContract C η ∂σ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hf.symm.trans ?_)
      filter_upwards [Lp.coeFn_smul (3 * k) (sphereMul 5 a (selfModeContract C)),
        coeFn_sphereMul 5 a (selfModeContract C)] with η h₁ h₂
      unfold f
      rw [h₁, Pi.smul_apply, h₂]
      rfl
    rw [hi, mul_pow]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
    have hd : 3 * k * u = D := mul_div_cancel₀ D (mul_ne_zero (by norm_num) hk.ne')
    rw [← hd]
    unfold E
    ring

end HarmonicMap
