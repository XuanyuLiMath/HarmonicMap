module

public import HarmonicMap.Defs.HarmonicLadder
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The diagonal multiplier integral in an eigenbasis

III.2C.2, `main.tex` lines 11284–11318. The quadratic multiplier
is a weighted sum of squared coordinates. Each coordinate product
with an arbitrary scalar class in L² is itself in L².
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Testing the quadratic multiplier on a square gives the eigenvalue-weighted slice masses. -/
theorem self_multiplier_frame (T : 𝕄) (e : OrthonormalBasis (Fin 6) ℝ 𝔽) (t : Fin 6 → ℝ)
    (he : ∀ k, Matrix.toEuclideanLin T (e k) = t k • e k) (φ : 𝓛) :
    Integrable (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * (φ η) ^ 2) σ ∧
      (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * (φ η) ^ 2 ∂σ) =
        ∑ k, t k * ‖sphereMul 5 (e k) φ‖ ^ 2 := by
  have hT (w : 𝔽) : ⟪w, Matrix.toEuclideanLin T w⟫ = ∑ k, t k * ⟪w, e k⟫ ^ 2 := by
    have hw : Matrix.toEuclideanLin T w = ∑ k, ⟪e k, w⟫ • (t k • e k) := by
      conv_lhs => rw [← e.sum_repr' w]
      simp only [map_sum, map_smul, he]
    rw [hw, inner_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm w (e k)]
    ring
  have hi (k) : Integrable (fun η => t k * (sphereMul 5 (e k) φ η) ^ 2) σ :=
    (Lp.memLp (sphereMul 5 (e k) φ)).integrable_sq.const_mul _
  have hp : (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * (φ η) ^ 2)
      =ᵐ[σ] fun η => ∑ k, t k * (sphereMul 5 (e k) φ η) ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun k => coeFn_sphereMul 5 (e k) φ] with η hη
    rw [hT, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [hη k, mul_pow, mul_assoc]
  refine ⟨(integrable_finsetSum _ fun k _ => hi k).congr hp.symm, ?_⟩
  rw [integral_congr_ae hp, integral_finsetSum _ fun k _ => hi k]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- A trace-free quadratic has zero diagonal pairing with every constant harmonic. -/
theorem self_multiplier_frame_zero (T : 𝕄) (e : OrthonormalBasis (Fin 6) ℝ 𝔽)
    (t : Fin 6 → ℝ) (he : ∀ k, Matrix.toEuclideanLin T (e k) = t k • e k)
    (ht : ∑ k, t k = 0) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 0) :
    (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * (φ η) ^ 2 ∂σ) = 0 := by
  have hm (k) : ‖sphereMul 5 (e k) φ‖ ^ 2 = ‖φ‖ ^ 2 / 6 := by
    have h := (sphereMul_mem_of_zero (e.norm_eq_one k) hφ).2
    norm_num at h
    rw [eq_div_iff (by norm_num : (6 : ℝ) ≠ 0), mul_comm]
    exact h
  rw [(self_multiplier_frame T e t he φ).2]
  simp only [hm, ← sum_mul, ht, zero_mul]

end HarmonicMap
