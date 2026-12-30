module

public import HarmonicMap.SixSphere.SelfWRFourSquare
import Mathlib.Tactic.Linarith

/-!
# The weak parameter in (FI6)

III.7C.1 of `main.tex`. Scale the weak moment estimate from (WR4)
by the squared last coordinate and divide by the weak denominator `B_*` in (ET).
-/

public section

namespace HarmonicMap

/-- The weak coefficient and its quotient by the remaining budget in (FI6). -/
theorem self_mi_weak (a b y : ℝ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let l := a ^ 2
    let R := (0.15 * b ^ 2 + 6.5 * y ^ 2) / 0.03857
    let δ := a * (b + 95 * y)
    let B := 4.52 - 2.23 * p ^ 2
    0 < B ∧ δ ^ 2 ≤ 5.4 * (10 * l) * R ∧ δ ^ 2 / B ≤ 5.4 * (10 * l) * R / B := by
  intro l R δ B
  have hB : 0 < B := by
    unfold B
    linarith only [pow_le_pow_left₀ hp hp' 2]
  have hm : (b + 95 * y) ^ 2 ≤ 54 * R := self_wr_four_moment b y
  have hδ : δ ^ 2 ≤ 5.4 * (10 * l) * R := by
    unfold δ l
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg a)]
  exact ⟨hB, hδ, div_le_div_of_nonneg_right hδ hB.le⟩

end HarmonicMap
