module

public import HarmonicMap.SixSphere.SelfAngularFrame
public import HarmonicMap.LinearAlgebra.OrthonormalTrace
import Mathlib.Tactic.Ring

/-!
# Angular and axial contributions to the energy

III.2A.2, `main.tex` lines 10548–10561. Projecting a derivative onto
the angular tangents removes the radial rank-one term. The radial
derivative of the homogeneous extension vanishes, so this term combines
with the last column to give the full axial contribution.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem projection_trace (L : 𝔽 →L[ℝ] 𝔼) (b : OrthonormalBasis (Fin 6) ℝ 𝔽)
    (w : 𝔽) (hw : ‖w‖ = 1) :
    (∑ i, ‖L (b i - (⟪w, b i⟫ : ℝ) • w)‖ ^ 2) =
      (∑ i, ‖L (b i)‖ ^ 2) - ‖L w‖ ^ 2 := by
  have hs : (∑ i, (⟪w, b i⟫ : ℝ) * ⟪L (b i), L w⟫) = ‖L w‖ ^ 2 := by
    have he : (∑ i, (⟪w, b i⟫ : ℝ) • L (b i)) = L w := by
      conv_rhs => rw [← b.sum_repr' w, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, real_inner_comm (b i) w]
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; rw [← he]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have hi := b.sum_sq_inner_left w
  rw [hw, one_pow] at hi
  simp only [map_sub, map_smul, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hs, hi]
  ring

/-- Squared trace of the derivative on an angular slice. No radius is inverted. -/
theorem self_cylinder_trace (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (w : 𝔽) (hw : ‖w‖ = 1) (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1)
    (D : 𝔼 →L[ℝ] 𝔼) (hd : D (B (r • w) + z • e (Fin.last 6)) = 0) :
    let b := EuclideanSpace.basisFun (Fin 6) ℝ
    (∑ i, ‖D (B (r • (b i - (⟪w, b i⟫ : ℝ) • w)))‖ ^ 2) =
      (1 - z ^ 2) * (∑ i, ‖D (e i)‖ ^ 2) - ‖D (e (Fin.last 6))‖ ^ 2 := by
  intro b
  let L := r • (D.comp B.toContinuousLinearMap)
  have he (v : 𝔽) : D (B (r • v)) = L v := by rw [map_smul, map_smul]; rfl
  have hi (i : Fin 6) : B (b i) = e i.castSucc := by
    rw [hB]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
      ite_smul]
  have hl (i : Fin 6) : ‖L (b i)‖ ^ 2 = r ^ 2 * ‖D (e i.castSucc)‖ ^ 2 := by
    rw [← he, map_smul, hi, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [map_add, he, map_smul] at hd
  have hm : ‖L w‖ ^ 2 = z ^ 2 * ‖D (e (Fin.last 6))‖ ^ 2 := by
    rw [eq_neg_of_add_eq_zero_left hd, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [he]
  rw [projection_trace L b w hw, hm, Fin.sum_univ_castSucc (f := fun i => ‖D (e i)‖ ^ 2)]
  simp only [hl, ← mul_sum, eq_sub_of_add_eq hr]
  ring

end HarmonicMap
