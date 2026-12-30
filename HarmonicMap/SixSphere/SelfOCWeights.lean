module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weight ratios for the first odd pairing

III.5D.3 and III.5E.1 of `main.tex`. Use the degree-five Bernstein basis
after clearing the quadratic weights. Two weighted squares absorb the
negative coefficients of the first difference.
-/

public section

namespace HarmonicMap

/-- The two positive weights in (OC2) and the three comparisons used for (OC3). -/
theorem self_oc_weights {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let x := 1 - s
    let W_Y := 38 + 78.29 * s - 41.295 * r - 9.887 * r ^ 3
    let W_Z := 32 + 94.10 * s - 45.715 * r - 9.887 * r ^ 3
    let L₁ := 5.35 + 2.2 * x / s
    let L_h := 3.5 + 2.4 * x / s
    let R_A := 1.29 - 0.35 * s
    let R_N := 1.07 - 0.32 * s
    let R_h := 1 + 0.60 * s
    0 < W_Y ∧ 0 < W_Z ∧ W_Y / W_Z ≤ R_A ∧
      W_Y / (W_Z + 6.12 + 12.67 * s) ≤ R_N ∧ L₁ / L_h ≤ R_h := by
  intro s x W_Y W_Z L₁ L_h R_A R_N R_h
  have hs : 0 < s := pow_pos hr 2
  have hx : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ hr.le hr')
  have h₃ := mul_le_mul_of_nonneg_right hr' (sq_nonneg r)
  have hy : 0 < W_Y := by
    unfold W_Y s
    linarith only [h₃, sq_nonneg (r - 0.4), hr]
  have hz : 0 < W_Z := by
    unfold W_Z s
    linarith only [h₃, sq_nonneg (r - 0.4), hr]
  have hl : 0 < L_h := by unfold L_h; positivity
  have h (i j : ℕ) : 0 ≤ r ^ i * (1 - r) ^ j :=
    mul_nonneg (pow_nonneg hr.le _) (pow_nonneg (sub_nonneg.mpr hr') _)
  refine ⟨hy, hz, (div_le_iff₀ hz).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_,
    (div_le_iff₀ hl).mpr ?_⟩
  · have e₀ := mul_nonneg (pow_nonneg (sub_nonneg.mpr hr') 3)
      (sq_nonneg (1 - r - 1.5 * r))
    have e₁ := mul_nonneg (mul_nonneg hr.le (sq_nonneg (1 - r)))
      (sq_nonneg (1 - r - 3 * r))
    unfold W_Y R_A W_Z s
    linarith only [e₀, e₁, h 0 5, h 1 4, h 2 3, h 3 2, h 4 1, h 5 0]
  · unfold W_Y R_N W_Z s
    linarith only [h 0 5, h 1 4, h 2 3, h 3 2, h 4 1, h 5 0]
  · unfold L₁ R_h L_h x
    field_simp
    linarith only [sq_nonneg (s - 0.5), hs]

end HarmonicMap
