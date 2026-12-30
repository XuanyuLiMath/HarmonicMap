module

public import HarmonicMap.SixSphere.SelfMomentNineWeak
import Mathlib.Tactic.Linarith

/-!
# Weak degree costs with the even contraction

III.3E.5, `main.tex` lines 13411–13434. The full nonzonal
quadratic has two orthogonal parts. Both use two units of their
own reserve. The linear term needs only the angular-one part.
-/

public section

namespace HarmonicMap

/-- Charge all four weak couplings to the weak reserves. -/
theorem self_moment_weak_price {β m l G H R b N W S A B C D : ℝ}
    (hβ : 0 ≤ β) (hm : m ≤ 0.232) (hl : 0 ≤ l) (hN : 2 ≤ 16.1 + 6 * m)
    (hR : R ^ 2 = G ^ 2 + H ^ 2) (hS : 2 * G ^ 2 + 0.038 * b ^ 2 ≤ S)
    (hA : A ≤ 0.648 * Real.sqrt l * H) (hB : B ≤ 2.48 * R * W)
    (hC : C ≤ 0.662 * b * W) (hD : D ≤ 2.59 * N * W) :
    -(0.023 * l) ≤ β ^ 2 * (6.72 * H ^ 2 + S) + 6 * (1 - m) * W ^ 2 +
      (16.1 + 6 * m) * (β ^ 2 * N ^ 2) - β * (A + B + C + D) := by
  have h := self_moment_nine_weak (β * R) (β * N) W (β * b) (β * H) m l hm hl
  rw [mul_pow β R, hR] at h
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA hB) hC) hD) hβ
  linarith only [h, hh, mul_le_mul_of_nonneg_left hS (sq_nonneg β),
    mul_le_mul_of_nonneg_right hN (mul_nonneg (sq_nonneg β) (sq_nonneg N))]

end HarmonicMap
