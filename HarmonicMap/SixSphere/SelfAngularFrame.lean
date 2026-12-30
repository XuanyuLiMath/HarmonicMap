module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin

/-!
# The six angular coordinates and the last axis

III.2A.1, `main.tex` lines 10425–10445. Use the first six frame
vectors to embed the angular space isometrically. The remaining
coordinate is the component along the orthogonal seventh axis.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The angular isometry of a frame and the decomposition along its last axis. -/
theorem self_angular_frame (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    ∃ B : 𝔽 →ₗᵢ[ℝ] 𝔼,
      (∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc) ∧
      (∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ)) ∧
      ∀ ξ : 𝔼, ξ = B (WithLp.toLp 2 (fun i : Fin 6 => ⟪ξ, e i.castSucc⟫)) +
        (⟪ξ, e (Fin.last 6)⟫ : ℝ) • e (Fin.last 6) := by
  let b := EuclideanSpace.basisFun (Fin 6) ℝ
  let v := fun i : Fin 6 => e i.castSucc
  let L : 𝔽 →ₗ[ℝ] 𝔼 := b.toBasis.constr ℝ v
  have hL (i : Fin 6) : L (b.toBasis i) = e i.castSucc := b.toBasis.constr_basis ℝ v i
  have ho : Orthonormal ℝ (L ∘ b.toBasis) := by
    rw [show L ∘ b.toBasis = v from funext hL]
    exact e.orthonormal.comp Fin.castSucc (Fin.castSucc_injective 6)
  let B := L.isometryOfOrthonormal (v := b.toBasis) b.orthonormal ho
  have hB (y : 𝔽) : B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc := by
    have h : (∑ i, y i • b.toBasis i) = y := b.sum_repr y
    change L y = _
    simpa only [map_sum, map_smul, hL] using (congrArg L h).symm
  refine ⟨B, hB, fun y => ?_, fun ξ => ?_⟩
  · rw [hB, sum_inner]
    refine sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, e.inner_eq_zero (Fin.castSucc_lt_last i).ne, mul_zero]
  · have h := e.sum_repr' ξ
    rw [Fin.sum_univ_castSucc] at h
    rw [hB]
    simp_rw [real_inner_comm ξ] at h
    exact h.symm

/-- Pythagoras for the angular vector and the axial coordinate. -/
theorem self_angular_norm (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1) (y : 𝔽) (z : ℝ) :
    ‖B y + z • a‖ ^ 2 = ‖y‖ ^ 2 + z ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, h, mul_zero, mul_zero, add_zero,
    B.norm_map, norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs]

end HarmonicMap
