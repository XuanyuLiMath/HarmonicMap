module

public import HarmonicMap.SixSphere.SelfWRFourPay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The combined scalar cost of (4B.2)

III.4B.6 of `main.tex`. The minimum records the two ways to use
the last quadratic form in (WR4) and (4B.4).
-/

public section

namespace HarmonicMap

/-- Add the six projection estimates to the low quadratic. -/
theorem self_wr_four_collect (b v α Z E L X a u j k w c d : ℝ)
    (he : 0 ≤ E) (hl : 0 ≤ L) (hx : 0 ≤ X) (hα : α ^ 2 ≤ 0.10) :
    let l := α ^ 2
    let μ := v - 0.2 * b
    let R := selfWRSixR b (10 * v)
    let Q := 18 * (μ + b / 2) ^ 2 - 7.5 * μ ^ 2 - 3.90 * b ^ 2
    let T := min (88 * v ^ 2) (70 * v ^ 2 - Q)
    a ^ 2 ≤ 0.26 * R * E → u ^ 2 ≤ 0.65 * L →
    |j| ≤ 0.06 * (|b| + |v|) →
    k ^ 2 ≤ (21 * b ^ 2 - 62 * b * v + 57 * v ^ 2) * X →
    w ^ 2 ≤ R * (4.2 * b ^ 2 + 11 * b * v + 60 * v ^ 2) * E →
    c ^ 2 ≤ (0.689 * |b| + 2.293 * |v|) ^ 2 * L →
    0.84 * b ^ 2 + 26.3 * b * v - 74 * v ^ 2 ≤ d →
    -0.31 * l * R - l * T - 1.5 * L - 3.6 * R * E - 11 * X -
      (0.26 + 0.65 * l + 0.06) * Z ^ 2 ≤
      l * d + 2 * l * c + 2 * α * w + 2 * α * (k + Z * j) + 2 * Z * (α * u - a) := by
  intro l μ R Q T ha hu hj hk hw hc hd
  have hr : 0 ≤ R := by unfold R selfWRSixR; positivity
  have h₁ := self_wr_four_axial b v α Z R E L a u j hr he hl ha hu hj
  have h₂ := self_wr_four_transverse b v α R E L X k w c hr he hl hx hα hk hw hc
  let J := 0.84 * b ^ 2 + 26.3 * b * v - 74 * v ^ 2 -
      (0.10 * b ^ 2 + 0.50 * v ^ 2) - (0.136 * b ^ 2 + 4 * v ^ 2) -
      (21 * b ^ 2 - 62 * b * v + 57 * v ^ 2) / 11 -
      (4.2 * b ^ 2 + 11 * b * v + 60 * v ^ 2) / 2.6
  have h₃ : -0.31 * R - T ≤ J := by
    unfold T
    rcases le_total (88 * v ^ 2) (70 * v ^ 2 - Q) with h | h
    · rw [min_eq_left h]
      exact (self_wr_four_low b v).1
    · rw [min_eq_right h]
      exact (self_wr_four_low b v).2
  unfold J at h₃
  unfold l
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg α)
  have h₅ := mul_le_mul_of_nonneg_left hd (sq_nonneg α)
  dsimp only at h₁ h₂
  ring_nf at h₁ h₂ h₄ h₅ ⊢
  linarith only [h₁, h₂, h₄, h₅]

end HarmonicMap
