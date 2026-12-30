module

public import HarmonicMap.SixSphere.SelfAKPair
public import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Prod

/-!
# Recovering the source coordinates of (FL2)

III.6B.4 of `main.tex`. Evaluating the source on the scalar unit and
the two families of matrix units gives its three coefficients.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem mq_matrix (f : 𝕄 →ₗ[ℝ] ℝ) (M : 𝕄) :
    f M = (Matrix.of (fun i j : Fin 6 => f (Matrix.single i j 1)) * Mᵀ).trace := by
  rw [self_ak_pair]
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : Matrix.single i j (M i j) = M i j • (Matrix.single i j 1 : 𝕄) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, smul_eq_mul, mul_comm]

/-- Recover the scalar and Frobenius pairings of the source from its basis values. -/
theorem self_mq_entries (F : ℝ × 𝕄 × 𝕄 → ℝ)
    (hf : ∀ (x y : ℝ × 𝕄 × 𝕄) (t : ℝ), F (x + t • y) = F x + t * F y)
    (h : ℝ) (S N : 𝕄) :
    let G := Matrix.of (fun i j : Fin 6 => F (0, Matrix.single i j 1, 0))
    let J := Matrix.of (fun i j : Fin 6 => F (0, 0, Matrix.single i j 1))
    F (h, S, N) = F (1, 0, 0) * h + (G * Sᵀ).trace + (J * Nᵀ).trace := by
  intro G J
  have h₀ : F 0 = 0 := by
    have he := hf 0 0 1
    rw [one_smul, zero_add, one_mul] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  let f : (ℝ × 𝕄 × 𝕄) →ₗ[ℝ] ℝ :=
    { toFun := F
      map_add' := fun x y => by simpa only [one_smul, one_mul] using hf x y 1
      map_smul' := fun t x => by
        simpa only [zero_add, h₀, RingHom.id_apply, smul_eq_mul] using hf 0 x t }
  let g := f.comp (LinearMap.inr ℝ ℝ (𝕄 × 𝕄))
  have hS : f (0, S, 0) = (G * Sᵀ).trace := mq_matrix (g.comp (LinearMap.inl ℝ 𝕄 𝕄)) S
  have hN : f (0, 0, N) = (J * Nᵀ).trace := mq_matrix (g.comp (LinearMap.inr ℝ 𝕄 𝕄)) N
  have he : (h, S, N) = h • ((1, 0, 0) : ℝ × 𝕄 × 𝕄) + (0, S, 0) + (0, 0, N) := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, zero_add,
      add_zero]
  change f (h, S, N) = _
  rw [he, map_add, map_add, map_smul, smul_eq_mul, hS, hN, mul_comm h]
  rfl

end HarmonicMap
