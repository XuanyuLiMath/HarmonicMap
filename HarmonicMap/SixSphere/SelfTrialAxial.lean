module

public import HarmonicMap.SixSphere.MatchedTest
import Mathlib.Tactic.Ring

/-!
# Pairings against the axial derivative

III.2A.4, `main.tex` lines 10791–10818. The rank-one height map allows
the interchange identity to turn a trace into a single column pairing.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem trial_rank_current (u v : 𝔼 → 𝔼) (a b ξ : 𝔼) :
    let L := (innerSL ℝ a).smulRight b
    currentPairing (d := 6) u v L ξ = ⟪u ξ, v ξ⟫ * ⟪conformalField u a ξ, b⟫ -
      ⟪u ξ, b⟫ * ⟪conformalField u a ξ, v ξ⟫ := by
  intro L
  let e := EuclideanSpace.basisFun (Fin 7) ℝ
  have h (c : 𝔼) : (∑ i, ⟪a, e i⟫ * ⟪conformalField u (e i) ξ, c⟫) =
      ⟪conformalField u a ξ, c⟫ := by
    have he := congrArg (fun y => (⟪fderiv ℝ (homExt u) ξ y, c⟫ : ℝ)) (e.sum_repr' a)
    simpa only [map_sum, map_smul, sum_inner, real_inner_smul_left, real_inner_comm a,
      conformalField] using he
  rw [← h b, ← h (v ξ), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [L, e, EuclideanSpace.basisFun_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_smul_right]
  ring

/-- Rotation pairing in the seventh column, reduced to a scalar current. -/
theorem self_trial_axial_pair {u v : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b : 𝔼)
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) :
    let F := conformalField u a
    shiftedJacobiBilin (hShift 6) u (arrayColumn (d := 6) u v 0 b) F =
      2.25 * ∫ ξ : 𝕊, ⟪u ξ, v ξ⟫ * ⟪F ξ, b⟫ - ⟪u ξ, b⟫ * ⟪F ξ, v ξ⟫ ∂μ := by
  intro F
  rw [shiftedJacobiBilin_comm, shiftedJacobiBilin_conformalField hu hharm _ a
    (arrayColumn_isLinkVariation hu hv 0 b)]
  rw [show hShift 6 - (6 : ℕ) + 2 = (2.25 : ℝ) by norm_num [hShift]]
  refine congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
  simp only [arrayColumn, conformalField, map_zero, zero_apply, add_zero,
    inner_sub_right, real_inner_smul_right, F]

/-- The three axial mixed terms of (W7) before eliminating the current. -/
theorem self_trial_axial {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b : 𝔼)
    (T : 𝔼 →L[ℝ] 𝔼) (k : 𝔼 → ℝ) (hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ) :
    let F := conformalField u a
    let J := fun ξ => ⟪u ξ, T ξ⟫ * ⟪F ξ, b⟫ - ⟪u ξ, b⟫ * ⟪F ξ, T ξ⟫
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ) • b
    let V := arrayColumn (d := 6) u (fun ξ => k ξ • T ξ) 0 b
    let P := arrayColumn (d := 6) u u 0 b
    let K := reducedBilin (d := 6) 6 (hShift 6) u
    let B := shiftedJacobiBilin (hShift 6) u
    K 0 T Z 0 = 2.25 * (∫ ξ : 𝕊, J ξ ∂μ) ∧
      B V F = 2.25 * (∫ ξ : 𝕊, k ξ * J ξ ∂μ) ∧
      B P F = 6 * 2.25 * ∫ ξ : 𝕊, ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, b⟫ ∂μ := by
  intro F J Z V P K B
  refine ⟨?_, ?_, ?_⟩
  · let L := (innerSL ℝ a).smulRight b
    have he : Z = fun ξ => L ξ := by
      funext ξ
      unfold Z L
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm ξ a]
    have hr := reducedBilin_conformal hu hharm 6 (hShift 6)
      (contDiffOn_homExt_clm L) T 0 (EuclideanSpace.basisFun (Fin 7) ℝ)
    simp only [zero_apply, inner_zero_right, zero_mul, Finset.sum_const_zero, add_zero] at hr
    rw [he]
    refine hr.trans ?_
    rw [integral_currentPairing_comm hu hharm T L,
      show hShift 6 - (6 : ℕ) + 2 = (2.25 : ℝ) by norm_num [hShift]]
    exact congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      trial_rank_current u T a b ξ))
  · have hv : ContDiffOn ℝ ∞ (homExt fun ξ => k ξ • T ξ) {0}ᶜ :=
      hk.smul (contDiffOn_homExt_clm T)
    refine (self_trial_axial_pair hu hharm a b hv).trans ?_
    refine congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
    simp only [J, real_inner_smul_right]
    ring
  · have h₁ (ξ : 𝕊) : ⟪u ξ, u ξ⟫ = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.property),
        one_pow]
    have h₂ (ξ : 𝕊) : ⟪conformalField u a ξ, u ξ⟫ = (0 : ℝ) :=
      (real_inner_comm _ _).trans ((conformalField_isLinkVariation hu a).2 ξ ξ.property)
    refine (self_trial_axial_pair hu hharm a b hu.contDiffOn).trans ?_
    simp only [h₁, h₂, one_mul, mul_zero, sub_zero]
    rw [integral_inner_conformalField hu, sphere_integral_inner_mul_inner hu.contDiffOn]
    push_cast
    ring

end HarmonicMap
