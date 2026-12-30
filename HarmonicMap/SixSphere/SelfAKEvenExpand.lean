module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKCenter
public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.SixSphere.SelfAKMatrix
public import HarmonicMap.SixSphere.SelfAKFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expansion about the mean angular matrix

III.5A.3 of `main.tex`. The mean commutes with the multiplier. Remove the trace of
their product before estimating its pairing with the deviation.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The constant contraction loses at most 6.364 p times the squared norm. -/
theorem self_ak_constant_pair (v M : 𝕄) (hv : vᵀ = v) (hz : v.trace = 0)
    (hM : M = (Real.sqrt 24 / 4) • ((54 : ℝ) • v)) {p : ℝ} (hp : 0 ≤ p)
    (hk : 54 * ‖v‖ ≤ 7.114 * p) :
    -(6.364 * p) * ‖v‖ ^ 2 ≤ (v * M * vᵀ).trace := by
  have h := self_ak_pair_sq (v * M) v hz
  rw [← self_ak_center] at h
  have he := self_ak_center_bound v M hv hz hM hp hk
  have hq := h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg ‖v‖))
  rw [neg_mul]
  refine (abs_le.mp ?_).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact hq.trans_eq (by ring)

/-- The squared norm after restoring the mean matrix. -/
theorem self_ak_restore (v R : 𝕄) :
    ‖v + R‖ ^ 2 = ‖v‖ ^ 2 + 2 * (v * Rᵀ).trace + ‖R‖ ^ 2 := by
  have h : (R * vᵀ).trace = (v * Rᵀ).trace := by
    rw [← trace_transpose (R * vᵀ), transpose_mul, transpose_transpose]
  rw [← self_ak_trace]
  simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add, self_ak_trace, h]
  ring

/-- Separate the multiplier on the deviations from the constant and mixed terms. -/
theorem self_ak_even_expand (v R N : 𝕄) (hv : vᵀ = v) (hr : R.trace = 0)
    (hn : Nᵀ = -N) (H h₀ p t : ℝ) :
    let M := (Real.sqrt 24 / 4) • ((54 : ℝ) • v)
    let m := fun A B : 𝕄 => (A * M * Bᵀ).trace
    let Q := (1 + 0.002 * t) * m R R + 2 * (1 - t / 600) * m N R + m N N -
      (1 + 0.005 * t) * H * (((54 : ℝ) • v) * Rᵀ).trace
    let w := (0.005 - 0.0025 * 54 * h₀) • v +
      (0.002 : ℝ) • (v * M - ((v * M).trace / 6) • (1 : 𝕄))
    let A := (v * Rᵀ).trace
    selfAKEvenTerms v (v + R) N (h₀ + H) p t =
      (39.42 + 0.2365 * t - (0.46 + 0.005 * t) * 54 * (h₀ + H) -
        0.684 * p ^ 2) * ‖v‖ ^ 2 + (0.784 + 0.002 * t) * m v v +
      Q - 0.0335 * t * ‖R‖ ^ 2 - 0.684 * p ^ 2 * (‖R‖ ^ 2 + ‖N‖ ^ 2 + (h₀ + H) ^ 2) +
      2 * t * (0.0965 * A + (w * Rᵀ).trace) + 1.784 * m v R -
        (54 * h₀ + 1.368 * p ^ 2) * A := by
  intro M m Q w A
  have hm : Mᵀ = M := by unfold M; rw [transpose_smul, transpose_smul, hv]
  have hc : (M * vᵀ)ᵀ = M * vᵀ := by
    rw [transpose_mul, transpose_transpose, hm, hv]
    unfold M
    rw [smul_smul, Matrix.mul_smul, Matrix.smul_mul]
  have he : (N * M * vᵀ).trace = 0 := by
    rw [Matrix.mul_assoc, self_ak_skew_trace _ _ hc hn]
  have hw : (w * Rᵀ).trace =
      (0.005 - 0.0025 * 54 * h₀) * A + 0.002 * m v R := by
    unfold w
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, trace_add, trace_smul, trace_smul, trace_sub, trace_smul, trace_transpose,
      hr, smul_zero, sub_zero, smul_eq_mul, smul_eq_mul]
  rw [hw, selfAKEvenTerms]
  dsimp only
  have hM : (Real.sqrt 24 / 4) • ((54 : ℝ) • v) = M := rfl
  rw [hM]
  simp only [Q, A, m, self_ak_restore, transpose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, self_ak_trace, he, self_ak_swap M R v hm]
  ring

end HarmonicMap
