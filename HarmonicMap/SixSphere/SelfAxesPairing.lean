module

public import HarmonicMap.SixSphere.SelfAngularLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Testing the first angular mode by a symmetric trace-free matrix

III.2B.3 and III.2C.1, `main.tex` lines 11154–11178 and 11245–11275.
The contraction with a symmetric trace-free test matrix kills the trace
and skew parts of the first moment. The normalized test field therefore
recovers the Frobenius pairing with the symmetric angular coordinate.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem axes_pairing_matrix (M T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let t := M.trace / 6
    let K := M - t • (1 : 𝕄)
    let S := (2 * Real.sqrt 6)⁻¹ • (K + Kᵀ)
    (∑ i, ∑ j, T i j * S i j) = Real.sqrt 6 / 6 * ∑ i, ∑ j, T i j * M i j := by
  intro t K S
  let B := fun X : 𝕄 => ∑ i, ∑ j, T i j * X i j
  have h₁ : B (1 : 𝕄) = 0 := by
    simpa [B, Matrix.one_apply, Matrix.trace] using ht
  have h₂ (r : ℝ) (X : 𝕄) : B (r • X) = r * B X := by
    simp only [B, Matrix.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hK : B K = B M := by
    have he : B K = B M - B (t • (1 : 𝕄)) := by
      simp only [B, K, Matrix.sub_apply, mul_sub, sum_sub_distrib]
    rw [he, h₂, h₁, mul_zero, sub_zero]
  have hsym : B Kᵀ = B K := by
    unfold B
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hji : T j i = T i j := congrArg (fun X : 𝕄 => X i j) hs
    rw [Matrix.transpose_apply, hji]
  have hsum : B (K + Kᵀ) = B K + B Kᵀ := by
    simp only [B, Matrix.add_apply, mul_add, sum_add_distrib]
  change B S = Real.sqrt 6 / 6 * B M
  unfold S
  rw [h₂, hsum, hsym, hK]
  have hn := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  ring

/-- The normalized linear test extracts the symmetric trace-free part of the first mode. -/
theorem self_axes_pairing {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η)
    (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let M := Matrix.of (fun i j : Fin 6 => 6 * ∫ η, b η i * (η : 𝔽) j ∂σ)
    let t := M.trace / 6
    let K := M - t • (1 : 𝕄)
    let S := (2 * Real.sqrt 6)⁻¹ • (K + Kᵀ)
    Integrable (fun η : 𝕋 => ⟪b η, Real.sqrt 6 • Matrix.toEuclideanLin T (η : 𝔽)⟫) σ ∧
      (∫ η : 𝕋, ⟪b η, Real.sqrt 6 • Matrix.toEuclideanLin T (η : 𝔽)⟫ ∂σ) =
        ∑ i, ∑ j, T i j * S i j := by
  intro M t K S
  have hp (η : 𝕋) : ⟪b η, Real.sqrt 6 • Matrix.toEuclideanLin T (η : 𝔽)⟫ =
      ∑ i, ∑ j, (Real.sqrt 6 * T i j) * (b η i * (η : 𝔽) j) := by
    rw [real_inner_smul_right, PiLp.inner_apply, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, conj_trivial]
    change Real.sqrt 6 * ((∑ j, T i j * (η : 𝔽) j) * b η i) = _
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hi (i j : Fin 6) : Integrable (fun η : 𝕋 =>
      (Real.sqrt 6 * T i j) * (b η i * (η : 𝔽) j)) σ := by
    have ci := (EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp hb
    have cj := (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val : Continuous fun η : 𝕋 => (η : 𝔽))
    exact integrable_sphere_of_continuous 5 _ (continuous_const.mul (ci.mul cj))
  simp only [hp]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  have he : (∑ i, ∑ j, T i j * S i j) =
      Real.sqrt 6 / 6 * ∑ i, ∑ j, T i j * M i j := axes_pairing_matrix M T hs ht
  rw [he, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  simp only [M, Matrix.of_apply]
  ring

end HarmonicMap
