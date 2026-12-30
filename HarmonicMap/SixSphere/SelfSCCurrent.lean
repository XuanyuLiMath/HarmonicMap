module

public import HarmonicMap.Defs.SelfRadialPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Restoring the lowering component of the current

III.5C.3 of `main.tex`. Keep the coupling to the weighted projection
in the current. After subtracting the (AK0) term, the coupling
to the residual has exactly the opposite sign.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The polynomial expression for the potential times the weighted projection. -/
theorem self_sc_weight {s : ℝ} (hs : 0 < s) (b m : 𝔽) :
    let P := m + (s⁻¹ - 5 / 4) • b
    let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    V • P = (30.15375 - 3.2385 * s - 0.14025 * s ^ 2) •
      (s • m + (1 - 1.25 * s) • b) := by
  intro P V
  have hp : s • P = s • m + (1 - 1.25 * s) • b := by
    unfold P
    rw [smul_add, smul_smul, mul_sub, mul_inv_cancel₀ hs.ne']
    rw [show s * (5 / 4) = 1.25 * s by ring]
  rw [← hp, smul_smul, show V = (30.15375 - 3.2385 * s - 0.14025 * s ^ 2) * s by
    unfold V; ring]

/-- Write the two parts of the current against the same Y as in (AK0). -/
theorem self_sc_current (F Y b P Q A : 𝔽) (V u : ℝ) :
    let E := (2 : ℝ) • (V • P) + (62.4 : ℝ) • Q + (45 * u) • b
    let H := A + (1 / 6 : ℝ) • E
    ⟪F, A⟫ + ⟪(1 / 6 : ℝ) • (F + Real.sqrt 5 • Y), E⟫ -
      Real.sqrt 5 / 3 * V * ⟪F, Y⟫ =
      ⟪F, H⟫ + Real.sqrt 5 / 6 * (62.4 * ⟪Y, Q⟫ + 45 * u * ⟪Y, b⟫) -
        Real.sqrt 5 / 3 * V * ⟪F - P, Y⟫ := by
  intro E H
  unfold H E
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm Y P]
  ring

end HarmonicMap
