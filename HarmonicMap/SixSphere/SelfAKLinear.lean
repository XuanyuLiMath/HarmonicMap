module

public import HarmonicMap.SixSphere.SelfMultiplierProjection
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The angular multiplier on two linear fields

III.5A.1, (5A.1) of `main.tex`. Pair the degree-one projection of
the multiplier times one row against the corresponding linear row
of the other matrix, then sum over target coordinates.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_linear_row (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (q p : 𝔽) :
    let L := Matrix.toEuclideanLin T
    (∫ η : 𝕋, ⟪(η : 𝔽), L η⟫ * (⟪(η : 𝔽), q⟫ * ⟪(η : 𝔽), p⟫) ∂σ) =
      ⟪L q, p⟫ / 24 := by
  intro L
  let φ := harmonicProj 5 2 (fun η : 𝕋 => ⟪(η : 𝔽), L η⟫)
  obtain ⟨hφ, hd⟩ := self_multiplier_projection T hs ht
  obtain ⟨ψ, hψ, hp, -⟩ := exists_linear_mem (d := 5) p
  have hT : T.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  have hL := isSymmetric_toEuclideanLin_iff.mpr hT
  have hq : ⇑(dirStep 5 1 q φ) =ᵐ[σ] fun η => ⟪(η : 𝔽), L q⟫ / 4 := by
    filter_upwards [hd q] with η h
    rw [h, ← hL q (η : 𝔽), real_inner_comm]
  have hm : ⇑(sphereMul 5 q ψ) =ᵐ[σ] fun η => ⟪(η : 𝔽), q⟫ * ⟪(η : 𝔽), p⟫ := by
    filter_upwards [coeFn_sphereMul 5 q ψ, hp] with η h h'
    rw [h, h']
  have h := inner_dirStep_left 1 q φ hψ
  rw [inner_eq_integral_of_aeeq _ _ hq hp, inner_eq_integral_of_aeeq _ _ hφ hm] at h
  refine h.symm.trans ?_
  simp only [div_mul_eq_mul_div, integral_div, sphere_inner_moment, Nat.cast_ofNat]
  ring

/-- The normalized quadratic pairs two normalized linear profiles by a matrix trace. -/
theorem self_ak_linear (T P Q : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin T w⟫
    let B := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 6 • Matrix.toEuclideanLin A w
    (∫ η : 𝕋, θ η * ⟪B P η, B Q η⟫ ∂σ) = Real.sqrt 24 / 4 * (P * T * Qᵀ).trace := by
  intro θ B
  let R := fun (A : 𝕄) (i : Fin 6) => (WithLp.toLp 2 (A i) : 𝔽)
  let L := Matrix.toEuclideanLin T
  have hR (A : 𝕄) (i : Fin 6) (w : 𝔽) :
      ⟪w, R A i⟫ = (Matrix.toEuclideanLin A w i : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  have hB (w : 𝔽) : ⟪B P w, B Q w⟫ =
      6 * ∑ i, ⟪w, R Q i⟫ * ⟪w, R P i⟫ := by
    unfold B
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    simp only [hR, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  let F := fun (i : Fin 6) (η : 𝕋) =>
    ⟪(η : 𝔽), L η⟫ * (⟪(η : 𝔽), R Q i⟫ * ⟪(η : 𝔽), R P i⟫)
  have hi (i) : Integrable (F i) σ := by
    have hc : Continuous fun η : 𝕋 => L η :=
      L.continuous_of_finiteDimensional.comp continuous_subtype_val
    exact integrable_sphere_of_continuous 5 _ ((continuous_subtype_val.inner hc).mul
      ((continuous_subtype_val.inner continuous_const).mul
        (continuous_subtype_val.inner continuous_const)))
  have he (η : 𝕋) : θ η * ⟪B P η, B Q η⟫ = Real.sqrt 24 * 6 * ∑ i, F i η := by
    unfold F θ L
    rw [hB, ← mul_sum]
    ring
  have hr (i) : (∫ η, F i η ∂σ) = (P * (T * Qᵀ)) i i / 24 := by
    refine (ak_linear_row T hs ht (R Q i) (R P i)).trans ?_
    rw [hR]
    rfl
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  simp only [hr, ← sum_div, Matrix.mul_assoc, trace, diag_apply]
  ring

end HarmonicMap
