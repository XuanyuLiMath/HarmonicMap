module

public import HarmonicMap.Defs.SelfRadialPair
public import HarmonicMap.Defs.SelfSC

/-!
# Strong current on the even angular average

III.5C.3 of `main.tex`. The height variable t is signed.
The field Y is the lowering component of angular degree two and
D is its weighted derivative.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The terms of the strong current involving F and Y, including
the mixed term of (AK0) and the assigned part of the strong quadratic. -/
noncomputable def selfSCForm (b m : 𝔽) (t : ℝ) (F Y D : 𝔽) : ℝ :=
  let s := 1 - t ^ 2
  let r := Real.sqrt s
  let v := m + (0.2 : ℝ) • b
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let P := m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
  let W := (30.15375 - 3.2385 * s - 0.14025 * s ^ 2) •
    (s • m + (1 - 1.25 * s) • b)
  let E := (2 : ℝ) • W + (62.4 : ℝ) • P +
    (45 * (-1 + 9.4 * t ^ 2 - 7.2 * (t ^ 2) ^ 2)) • b
  let A := (63.75 * (1 + 0.10 * t ^ 2) * r) • j + selfPairP b v t
  (⟪F, A⟫ + ⟪(1 / 6 : ℝ) • (F + Real.sqrt 5 • Y), E⟫ - Real.sqrt 5 / 3 * V * ⟪F, Y⟫) +
    ((26 + 5.28 * s) * ‖Y‖ ^ 2 + 5.5 * ‖D‖ ^ 2)

/-- The two positive squares before the cost from (WH9). -/
noncomputable def selfSCShift (b m : 𝔽) (t : ℝ) (Y D : 𝔽) : ℝ :=
  let P := m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let w := t * (1 - 0.8 * t ^ 2)
  26 * ‖Y + (1 / Real.sqrt 5) • P‖ ^ 2 +
    5.5 * ‖D + (45 * Real.sqrt 5 / 66 * w) • b‖ ^ 2

/-- Their cost before integration. -/
noncomputable def selfSCCost (b m : 𝔽) (t : ℝ) : ℝ :=
  let P := m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let w := t * (1 - 0.8 * t ^ 2)
  5.2 * ‖P‖ ^ 2 + (45 ^ 2 * 5 / 792) * w ^ 2 * ‖b‖ ^ 2

end HarmonicMap
