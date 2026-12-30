module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The six terms involving the odd average

III.4B.4, `main.tex` lines 14309–14384. The displacement identity
separates the two trace terms in (WR4) from the six terms of (4B.2).
-/

public section

namespace HarmonicMap

/-- Pointwise decomposition of the odd-average integrand of (WR4). -/
theorem self_wr_four_terms (D A B F m α z U r H Hₑ η e Δ : ℝ) :
    let f := F + η
    let O := α * z + e
    let C := B + m
    let M := U * F - A
    let l := α ^ 2
    let x := z ^ 2
    H = f * O + Hₑ * H + Δ →
    -D * O ^ 2 + 2 * α * z * B * f * O + 2 * r * H * (α * z * U * f - A * O) =
      2 * α * z * m * Δ + 2 * α * z * m * Hₑ * H +
      l * x * (2 * C * F - D) + 2 * l * x * C * η + 2 * α * z * (C * F - D) * e +
      2 * α * z * (r * M - m) * H + 2 * H * (α * r * z * U * η - r * A * e) +
      (2 * α * z * C * e * η - D * e ^ 2) := by
  intro f O C M l x h
  dsimp only [f, O, C, M, l, x] at h ⊢
  linear_combination 2 * α * z * m * h

end HarmonicMap
