module

public import HarmonicMap.SixSphere.SelfAKLinear
public import HarmonicMap.SixSphere.SelfAxesCubic
public import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The radial contraction of a strong linear field

III.5A.1 of `main.tex`. The skew summand vanishes in the normal component.
The scalar summand pairs with the quadratic of the lowering matrix.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_zero_normal (N : 𝕄) (hn : Nᵀ = -N) (w : 𝔽) :
    ⟪w, Matrix.toEuclideanLin N w⟫ = 0 := by
  have h := LinearMap.adjoint_inner_left (Matrix.toEuclideanLin N) w w
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
    hn, map_neg, LinearMap.neg_apply, inner_neg_left, real_inner_comm w] at h
  linarith only [h]

/-- The scalar and symmetric pieces give the complete normal component of the field. -/
theorem self_ak_normal (S N : 𝕄) (hn : Nᵀ = -N) (h : ℝ) (η : 𝕋) :
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let B := Real.sqrt 6 • Matrix.toEuclideanLin P (η : 𝔽)
    2 * ⟪B, (η : 𝔽)⟫ = Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S η⟫ - 2 * h := by
  intro P B
  have h₆ : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  have h₂₄ : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hid : Matrix.toEuclideanLin (1 : 𝕄) = LinearMap.id := Matrix.toLpLin_one 2
  have hη := mem_sphere_zero_iff_norm.mp η.2
  rw [real_inner_comm (η : 𝔽) B]
  unfold B P
  rw [real_inner_smul_right, map_sub, map_add, map_smul, hid, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
    inner_add_right, ak_zero_normal N hn, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hη, h₂₄]
  field_simp
  ring

/-- The integrand of the second line of (5A.1) before angular averaging. -/
theorem self_ak_dot (T S N W : 𝕄) (hn : Nᵀ = -N) (h : ℝ) (η : 𝕋) :
    let θ := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin A w⟫
    let B := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 6 • Matrix.toEuclideanLin A w
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin W w⟫) • w -
        (Real.sqrt 6 * ‖w‖ ^ 2) • Matrix.toEuclideanLin W w)
    Real.sqrt 3 * (θ T η * ⟪B P η, H η⟫) =
      θ T η * θ S η * θ W η - 2 * h * (θ T η * θ W η) -
        θ T η * ⟪B P η, B W η⟫ := by
  intro θ B P H
  have h₃ : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have he : H η = (Real.sqrt 3)⁻¹ • ((2 * θ W η) • (η : 𝔽) - B W η) := by
    unfold H B θ
    rw [mem_sphere_zero_iff_norm.mp η.2, one_pow, mul_one, mul_assoc]
  rw [he, real_inner_smul_right, inner_sub_right, real_inner_smul_right]
  have hu : 2 * ⟪B P η, (η : 𝔽)⟫ = θ S η - 2 * h := self_ak_normal S N hn h η
  rw [← mul_assoc, mul_comm (Real.sqrt 3), mul_assoc, ← mul_assoc (Real.sqrt 3),
    mul_inv_cancel₀ h₃, one_mul]
  linarith only [congrArg (fun z => θ T η * θ W η * z) hu]

end HarmonicMap
