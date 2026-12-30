module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Combining the moment costs after centering

III.3E.2–3, `main.tex` lines 13134–13280. Use a single occurrence
of the weak correction. The even cost E may already have been
contracted by the square of the normalization factor.
-/

public section

namespace HarmonicMap

/-- Insert (M.2) before completing the two cubic squares. -/
theorem self_moment_four_collect {A B C D F G E K L N J W R X Y M T U s m v l : ℝ}
    (hl : 0 ≤ l) (hv : 0 ≤ v)
    (he : E ≤ A + (B + C + D - M - N))
    (ho : (A + B + C + D - M - N) +
      ((X + Y - K + R + F + G + L) + (1 - m) * J + (W - l * (0.0957 + v))) ≤
      -0.02577 * s - 3.112 * s * v + (23 / 63 - 0.3838) * l)
    (hc : T = X + Y + U) :
    let K₀ := K - 0.02577 * s - 3.112 * s * v + (0.0606 + 1.034 * v) * l
    E + (T + R + F + G + L) + (1 - m) * J + W ≤ K₀ + 0.0165 * l + U := by
  intro K₀
  unfold K₀
  linarith only [hl, mul_nonneg hl hv, he, ho, hc]

end HarmonicMap
