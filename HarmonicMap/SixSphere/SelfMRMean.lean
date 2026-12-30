module

public import HarmonicMap.Defs.SelfLAZero
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Linear maps for the mean contribution in (FL2)

III.6B.4 of `main.tex`. The degree-zero row is linear in the three
frame coordinates. For its derivative term the two matrices act by
their transposes on the first vector in the pairing.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- The mean row is a continuous linear functional on the three frame coordinates. -/
theorem self_mr_mean (U M H F : 𝔽) :
    ∃ L : 𝓦 →L[ℝ] ℝ, ∀ h S N, L (h, S, N) = selfLAZeroRow U M H F h S N := by
  let A : 𝓦 →ₗ[ℝ] ℝ :=
    { toFun := fun x => selfLAZeroRow U M H F x.1 x.2.1 x.2.2
      map_add' := by
        rintro ⟨h, S, N⟩ ⟨k, T, P⟩
        simp only [Prod.mk_add_mk, selfLAZeroRow, map_add, LinearMap.add_apply, inner_add_right]
        ring
      map_smul' := by
        rintro c ⟨h, S, N⟩
        simp only [Prod.smul_mk, RingHom.id_apply, smul_eq_mul, selfLAZeroRow, map_smul,
          LinearMap.smul_apply, real_inner_smul_right]
        ring }
  exact ⟨A.toContinuousLinearMap, fun _ _ _ => rfl⟩

/-- The mean row with vanishing first two inputs is an operator pairing. -/
theorem self_mr_zero :
    ∃ L : 𝓦 →L[ℝ] 𝔽 →L[ℝ] 𝔽, ∀ h S N H F, ⟪L (h, S, N) H, F⟫ =
      selfLAZeroRow 0 0 H F h S N := by
  let A : 𝓦 →ₗ[ℝ] 𝔽 →ₗ[ℝ] 𝔽 :=
    { toFun := fun x => (5 * x.1 / 6) • LinearMap.id -
        (Real.sqrt 6)⁻¹ • (toEuclideanLin x.2.1ᵀ + toEuclideanLin x.2.2ᵀ)
      map_add' := by
        rintro ⟨h, S, N⟩ ⟨k, T, P⟩
        simp only [Prod.mk_add_mk, transpose_add, map_add]
        module
      map_smul' := by
        rintro c ⟨h, S, N⟩
        simp only [Prod.smul_mk, RingHom.id_apply, smul_eq_mul, transpose_smul, map_smul]
        module }
  let B : 𝓦 →ₗ[ℝ] 𝔽 →L[ℝ] 𝔽 := LinearMap.toContinuousLinearMap.toLinearMap.comp A
  refine ⟨B.toContinuousLinearMap, ?_⟩
  intro h S N H F
  have ht (T : 𝕄) : ⟪toEuclideanLin Tᵀ H, F⟫ = ⟪H, toEuclideanLin T F⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
  change ⟪(5 * h / 6) • H - (Real.sqrt 6)⁻¹ •
    (toEuclideanLin Sᵀ H + toEuclideanLin Nᵀ H), F⟫ = _
  simp only [selfLAZeroRow, smul_zero, zero_add, zero_sub, neg_zero, inner_sub_left,
    inner_add_left, inner_neg_left, real_inner_smul_left, ht]
  ring

end HarmonicMap
