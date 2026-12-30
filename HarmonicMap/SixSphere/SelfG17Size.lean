module

public import HarmonicMap.SixSphere.SelfG16Moment
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp

/-!
# Size of the trace-free six-axis moment

III.1.25, `main.tex` lines 9963–9980. Use the Frobenius norm of the
diagonal matrix of centered singular values and the bounds in (VS).
-/

open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

/-- The trace-free moment (SM) and its normalized size. -/
theorem self_g_seventeen_sm {α : Fin 7 → ℝ} {s v : ℝ}
    (hs : 0 ≤ s) (hv : 0 ≤ v) :
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let V := (∑ i : Fin 6, (α i.castSucc - m) ^ 2) / 7
    let R := 75 * Real.pi / 256
    let S := (Real.sqrt 6 / (7 * R)) •
      Matrix.diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S‖ / 6.85
    V ≤ 0.29 * s * v → V < 0.01711 →
    ‖S‖ ^ 2 = 6 / (7 * R ^ 2) * V ∧ p ^ 2 ≤ 17 * s * v ∧ p < 1 := by
  intro m V R S p hV hV'
  have hR : 0.92038 < R := self_radial_reference_bounds.1
  have hR₀ : 0 < R := lt_trans (by norm_num) hR
  have hV₀ : 0 ≤ V := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hS : ‖S‖ ^ 2 = 6 / (7 * R ^ 2) * V := by
    unfold S V
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num), Matrix.frobenius_norm_diagonal, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have h : p ^ 2 ≤ 58.4 * V := by
    unfold p
    rw [div_pow, mul_pow, hS]
    have hc : (52 : ℝ) ^ 2 * (6 / (7 * R ^ 2)) / 6.85 ^ 2 ≤ 58.4 := by
      rw [← mul_div_assoc, div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (by norm_num) hR.le 2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hV₀)
    exact le_of_eq (by ring)
  refine ⟨hS, ?_, ?_⟩
  · linarith only [h, hV, mul_nonneg hs hv]
  · linarith only [h, hV', sq_nonneg (p - 1)]

end HarmonicMap
