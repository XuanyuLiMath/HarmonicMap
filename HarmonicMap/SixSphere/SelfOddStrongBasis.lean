module

public import HarmonicMap.SixSphere.SelfOddCubicMoment
import HarmonicMap.Analysis.L2Parseval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Angular-one projection of a strong cubic

III.3B.3, `main.tex` lines 12261–12370. Pair the six normalized
profiles with the input, then identify the squared coefficients
with the slices of its lowered tensor.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- Orthogonal splitting and slice normalization for the six angular-one modes. -/
theorem self_odd_strong_basis (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {U : Fin 6 → 𝓛}
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) :
    let a := fun i => ⟪U i, φ⟫
    let R := φ - ∑ i, a i • U i
    let z := fun i : Fin 6 => dirStep 6 0 (e (Fin.last 6))
      (dirStep 6 1 (e (Fin.last 6)) (dirStep 6 2 (e i.castSucc) φ))
    R ∈ sphericalHarmonic 6 3 ∧ (∀ i, ⟪U i, R⟫ = 0) ∧
      ‖φ‖ ^ 2 = (∑ i, a i ^ 2) + ‖R‖ ^ 2 ∧
      ∀ i, a i ^ 2 = 6237 / 16 * ‖z i‖ ^ 2 := by
  intro a R z
  have hR (i) : ⟪U i, R⟫ = 0 := by
    simp only [R, inner_sub_right, inner_sum, real_inner_smul_right, ho, mul_ite,
      mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, a, sub_self]
  refine ⟨Submodule.sub_mem _ hφ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (hU i)), hR, ?_, ?_⟩
  · have hsum : (∑ i, a i • U i) + R = φ := by
      unfold R
      rw [add_comm, sub_add_cancel]
    calc
      ‖φ‖ ^ 2 = ⟪(∑ i, a i • U i) + R, φ⟫ := by rw [hsum, real_inner_self_eq_norm_sq]
      _ = (∑ i, a i ^ 2) + ⟪R, φ⟫ := by
        simp only [inner_add_left, sum_inner, real_inner_smul_left, a, sq]
      _ = _ := by
        have he : ⟪R, φ⟫ = ‖R‖ ^ 2 := by
          rw [real_inner_comm, ← hsum]
          simp only [inner_add_left, sum_inner, real_inner_smul_left, hR, mul_zero,
            sum_const_zero, zero_add, real_inner_self_eq_norm_sq]
        rw [he]
  · intro i
    let t := ∫ ξ, ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9) * φ ξ ∂μ
    have hz : ‖z i‖ ^ 2 = t ^ 2 := (self_odd_cubic_moment e i hφ).2
    have ha : a i = Real.sqrt (6237 / 16) * t := by
      unfold a t
      rw [inner_eq_integral_of_aeeq (U i) φ (hu i) Filter.EventuallyEq.rfl,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      ring
    rw [ha, mul_pow, Real.sq_sqrt (by norm_num), hz]

end HarmonicMap
