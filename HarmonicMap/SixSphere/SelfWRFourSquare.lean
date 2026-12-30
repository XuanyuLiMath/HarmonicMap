module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The weak moment and the trace square in (WR4)

III.4B.4, `main.tex` lines 14352–14375. The moment budget controls
the mixed trace term by a square with coefficient 1.6. The remaining
part of the even trace dominates the corresponding odd trace mass.
-/

public section

namespace HarmonicMap

/-- The scalar deduction (4B.1) on the squared linear component of the trace. -/
theorem self_wr_four_linear (p l : ℝ) (hl : l ≤ 0.10) :
    let δ := 0.05 + 0.19 * p ^ 2
    7 * (0.26 + 0.65 * l + 0.06) + 0.86 * p ^ 2 - 8.88 * δ ≤
      7 * (0.26 + 0.065 + 0.06) - 0.444 ∧ 7 * (0.26 + 0.065 + 0.06) - 0.444 < (2.26 : ℝ) := by
  dsimp only
  exact ⟨by linarith only [hl, sq_nonneg p], by norm_num⟩

/-- The weak moment squared is bounded by 54 times its budget. -/
theorem self_wr_four_moment (b μ : ℝ) :
    let m := b + 95 * μ
    let R := (0.15 * b ^ 2 + 6.5 * μ ^ 2) / 0.03857
    m ^ 2 ≤ 54 * R := by
  dsimp only
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]
  linarith only [sq_nonneg (2 * b - μ), sq_nonneg b, sq_nonneg μ]

/-- The pointwise lower bound for the even and odd traces in (WR4). -/
theorem self_wr_four_square (b μ p α z Hₑ H : ℝ) :
    let m := b + 95 * μ
    let R := (0.15 * b ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let l := α ^ 2
    let x := z ^ 2
    let Q := 1 + 7.90 * p ^ 2 + 27 * l
    R ≤ 1 - 1.63 * l → |H| ≤ Hₑ →
    (7.90 * p ^ 2 - 1.6 * x) * H ^ 2 ≤ Q * Hₑ ^ 2 + 2 * α * z * m * Hₑ * H := by
  intro m R l x Q hR hH
  have hm : m ^ 2 ≤ 54 * R := self_wr_four_moment b μ
  have hl : 0 ≤ l := sq_nonneg α
  have h : l * m ^ 2 ≤ 1.6 * (1 + 27 * l) := by
    linarith only [mul_le_mul_of_nonneg_left hm hl, mul_le_mul_of_nonneg_left hR hl,
      sq_nonneg (10 * l - 1), sq_nonneg l]
  have hh := pow_le_pow_left₀ (abs_nonneg H) hH 2
  rw [sq_abs] at hh
  unfold Q x l
  unfold l at h
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg Hₑ),
    mul_le_mul_of_nonneg_left hh (sq_nonneg p), sq_nonneg (α * m * Hₑ + 1.6 * z * H)]

end HarmonicMap
