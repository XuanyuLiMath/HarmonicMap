module

public import HarmonicMap.SixSphere.ArrayTrace
import HarmonicMap.Link.FiveGram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear and conformal terms in the trial form

III.2A.3–4, `main.tex` lines 10753–10772 and 10792–10818. The two
mixed projection terms have the same coefficient. The strong
conformal trace omits exactly the energy of the last axis.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "μ" => sphereMeasure 𝔼

private theorem trial_linear_sum (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (T : 𝔼 →L[ℝ] 𝔼) (hlast : T (e (Fin.last 6)) = 0)
    (hT : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) (A : Fin 7 → Fin 7 → ℝ) :
    (∑ i, ∑ j, ⟪T (e i), T (e j)⟫ * A i j) =
      (∑ i, A i i) - A (Fin.last 6) (Fin.last 6) := by
  rw [Fin.sum_univ_castSucc, hlast]
  simp only [inner_zero_left, zero_mul, sum_const_zero, add_zero]
  conv_rhs => rw [Fin.sum_univ_castSucc, add_sub_cancel_right]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp only [hT, hlast, inner_zero_right, zero_mul, add_zero, f.inner_eq_ite,
    Fin.castSucc_inj, ite_mul, one_mul, sum_ite_eq, mem_univ, ite_true]

/-- The projection pairings, strong conformal trace, and last conformal column. -/
theorem self_trial_linear {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (hlast : T (e (Fin.last 6)) = 0) (hT : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) :
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ) • b
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let G := ∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂μ
    let K := reducedBilin (d := 6) 6 (hShift 6) u
    let R := reducedTrace (d := 6) 6 (hShift 6) u
    let H := shiftedJacobiForm (hShift 6) u
    K 0 T u 0 = 13.5 * (∫ ξ, τ ξ ∂μ) ∧
      K u 0 Z 0 = 13.5 * (∫ ξ, ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, b⟫ ∂μ) ∧
      R 0 T = 2.25 * (linkEnergy u - G) ∧
      H (conformalField u a) = 2.25 * G := by
  intro a b Z τ G K R H
  have hK (L M : 𝔼 →L[ℝ] 𝔼) : K u 0 L M =
      13.5 * (∫ ξ, ⟪u ξ, L ξ⟫ ∂μ) + 13.5 * (∫ ξ, ⟪u ξ, M ξ⟫ ∂μ) := by
    unfold K
    rw [(arrayForms_six hu hharm 6 L M e).1, (integral_inner_clm hu hharm L e).1,
      (integral_inner_clm hu hharm M e).1]
    push_cast
    ring
  have hδ : hShift 6 - ((6 : ℕ) : ℝ) + 2 = 2.25 := by norm_num [hShift]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold K
    rw [reducedBilin_comm]
    simpa [τ] using hK 0 T
  · let L := (innerSL ℝ a).smulRight b
    have hZ : Z = ⇑L := by
      funext ξ
      simp only [Z, L, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_comm a]
    rw [hZ, hK]
    simp [L, real_inner_smul_right, real_inner_comm a]
  · have h0 : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 => (0 : 𝔼)) {0}ᶜ := contDiffOn_const
    have hc (ξ : 𝔼) : currentPairing u (fun _ => 0) T ξ = 0 := by simp [currentPairing]
    have he : (∑ i, ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ) = linkEnergy u :=
      sum_integral_normSq_conformalField hu.contDiffOn e
    change reducedTrace (d := 6) 6 (hShift 6) u (fun _ => 0) T = _
    rw [← reducedBilin_diag, reducedBilin_conformal hu hharm 6 (hShift 6) h0 T T e,
      hδ, trial_linear_sum e f T hlast hT]
    simp only [hc, integral_zero, zero_add, real_inner_self_eq_norm_sq, he, G, a]
  · unfold H
    rw [← shiftedJacobiBilin_self, shiftedJacobiBilin_conformalField hu hharm _ a
      (conformalField_isLinkVariation hu a), hδ]
    simp only [real_inner_self_eq_norm_sq, G]

end HarmonicMap
