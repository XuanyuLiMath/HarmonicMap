module

public import HarmonicMap.SixSphere.SelfLBCubic
public import HarmonicMap.SixSphere.SelfModeAxis
import HarmonicMap.Sphere.DirStep

/-!
# Transferring an interaction from the cubic field

III.6A.5 of `main.tex`. Commute two scalar multipliers and use
self-adjointness. This keeps the signs of the last row of (TM).
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lb_cube_pair (a b : 𝔽) (x z q w : 𝓛)
    (h : Real.sqrt 3 • z = (4 * Real.sqrt 6) • sphereMul 5 b q - w) :
    Real.sqrt 3 * ⟪sphereMul 5 a x, z⟫ =
      4 * Real.sqrt 6 * ⟪sphereMul 5 a q, sphereMul 5 b x⟫ - ⟪sphereMul 5 a w, x⟫ := by
  have he : ⟪sphereMul 5 a x, sphereMul 5 b q⟫ =
      ⟪sphereMul 5 a q, sphereMul 5 b x⟫ :=
    (inner_sphereMul_comm a b x q).trans (real_inner_comm _ _)
  have hf : ⟪sphereMul 5 a x, w⟫ = ⟪sphereMul 5 a w, x⟫ :=
    (sphereMul_symm 5 a x w).trans (real_inner_comm _ _)
  rw [← real_inner_smul_right, h, inner_sub_right, real_inner_smul_right, he, hf]

/-- Replace the cubic by the linear field and a normal component in the product. -/
theorem self_lb_cubic_product (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) (y : 𝓑) :
    Real.sqrt 3 * selfModeProduct a y (selfLBCubic S) =
      4 * Real.sqrt 6 * ⟪sphereMul 5 a (selfLAQuadratic S), selfModeContract y⟫ -
        selfModeProduct a (selfLBField S) y := by
  rw [selfModeProduct, selfModeContract, inner_sum, selfModeProduct, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact lb_cube_pair a (EuclideanSpace.single k 1) (y k) _ _ _ ((self_lb_cubic S hs ht).2 k)

private theorem lb_cube_step (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) :
    Real.sqrt 3 • selfModeAxis a (selfLBCubic S) =
      (4 * Real.sqrt 6) • sphereMul 5 a (selfLAQuadratic S) - selfModeAxis a (selfLBField S) := by
  rw [← self_mode_contract_axial, selfModeAxis, selfModeContract, selfModeAxis,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, (self_lb_cubic S hs ht).2, smul_sub, selfModeAxial, map_smul,
    smul_comm (a k)]

/-- The parallel identity for the first contraction with the cubic. -/
theorem self_lb_cubic_axis (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (a : 𝔽) (y : 𝓑) :
    Real.sqrt 3 * ⟪selfModeContract y, selfModeAxis a (selfLBCubic S)⟫ =
      4 * Real.sqrt 6 * ⟪sphereMul 5 a (selfLAQuadratic S), selfModeContract y⟫ -
        ⟪selfModeContract y, selfModeAxis a (selfLBField S)⟫ := by
  rw [← real_inner_smul_right, lb_cube_step S hs ht, inner_sub_right,
    real_inner_smul_right, real_inner_comm (selfModeContract y) (sphereMul 5 a (selfLAQuadratic S))]

end HarmonicMap
