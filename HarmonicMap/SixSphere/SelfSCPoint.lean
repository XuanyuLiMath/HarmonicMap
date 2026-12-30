module

public import HarmonicMap.SixSphere.SelfSCCurrent
public import HarmonicMap.SixSphere.SelfSCSquares
public import HarmonicMap.SixSphere.SelfSCAbsorb
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The radial inequality before integration

III.5C.3 of `main.tex`. Complete the two squares in Y, use the
distinct portions of the weighted error exactly once, and keep
the divergence term for integration by parts.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Combine (AK0), the strong current and the six remaining units of weighted mass. -/
theorem self_sc_point {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (b P Q F Y D A W : 𝔽) (u w : ℝ) :
    let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let E := (2 : ℝ) • (V • P) + (62.4 : ℝ) • Q + (45 * u) • b
    let H := A + (1 / 6 : ℝ) • E
    let K := 5.2 * ‖Q‖ ^ 2 + (45 ^ 2 * 5 / 792) * w ^ 2 * ‖b‖ ^ 2
    26 * ‖Y + (1 / Real.sqrt 5) • Q‖ ^ 2 +
      5.5 * ‖D + (45 * Real.sqrt 5 / 66 * w) • b‖ ^ 2 - K +
      (⟪F, W⟫ - ‖H - W‖ ^ 2 / s / 24) ≤
      6 * (s * ‖F‖ ^ 2) + 24 * (s * ‖F - P‖ ^ 2) +
      (⟪F, A⟫ + ⟪(1 / 6 : ℝ) • (F + Real.sqrt 5 • Y), E⟫ - Real.sqrt 5 / 3 * V * ⟪F, Y⟫) +
      ((26 + 5.28 * s) * ‖Y‖ ^ 2 + 5.5 * ‖D‖ ^ 2) +
      45 * Real.sqrt 5 / 6 * (w * ⟪D, b⟫ - u * ⟪Y, b⟫) := by
  intro V E H K
  have hc : ⟪F, A⟫ + ⟪(1 / 6 : ℝ) • (F + Real.sqrt 5 • Y), E⟫ -
      Real.sqrt 5 / 3 * V * ⟪F, Y⟫ = ⟪F, H⟫ +
        Real.sqrt 5 / 6 * (62.4 * ⟪Y, Q⟫ + 45 * u * ⟪Y, b⟫) -
        Real.sqrt 5 / 3 * V * ⟪F - P, Y⟫ := self_sc_current F Y b P Q A V u
  have ha : Real.sqrt 5 / 3 * V * ⟪F - P, Y⟫ ≤
      24 * (s * ‖F - P‖ ^ 2) + 5.28 * s * ‖Y‖ ^ 2 :=
    self_sc_absorb hs.le hs' (F - P) Y
  unfold K
  rw [self_sc_squares, hc]
  linarith only [ha, self_sc_test hs F H W]

end HarmonicMap
