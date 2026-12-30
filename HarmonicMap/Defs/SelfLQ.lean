module

public import HarmonicMap.Defs.SelfLP

/-!
# The common bounds on the inverses of the three radial forms

III.7B.1 of `main.tex`. The two complementary columns have
the same floor and constant correction. The last row of
(EV7) uses the larger correction and the smaller floor.
-/

@[expose] public section

namespace HarmonicMap

/-- The floor on the lowering column in (FI2). -/
noncomputable def selfLQY (p g δ c : ℝ) : ℝ :=
  61 - 5.8 * p + 18 * g + 33 * δ - c * (g + δ)

/-- The floor on the complementary columns in (FI2). -/
noncomputable def selfLQZ (p g δ c : ℝ) : ℝ :=
  selfLQY p g δ c - 14

/-- The constant-mode floor on Y in (FI2). -/
noncomputable def selfLQAY (p g δ c : ℝ) : ℝ :=
  selfLPA 37.9 8.9 p g δ c

/-- The constant-mode floor on the complementary columns in (FI2). -/
noncomputable def selfLQAZ (p g δ c : ℝ) : ℝ :=
  selfLPA 39.1 6.36 p g δ c

/-- The constant-mode correction on Y. -/
noncomputable def selfLQMuY (p g δ c : ℝ) : ℝ :=
  (selfLQAY p g δ c)⁻¹ - (selfLQY p g δ c)⁻¹

/-- The constant-mode correction on the complementary columns. -/
noncomputable def selfLQMuZ (p g δ c : ℝ) : ℝ :=
  (selfLQAZ p g δ c)⁻¹ - (selfLQZ p g δ c)⁻¹

/-- The common correction for the skew source in the last row of (EV7). -/
noncomputable def selfLQMuN (p g δ c : ℝ) : ℝ :=
  max (selfLQMuY p g δ c) (selfLQMuZ p g δ c)

/-- The conditions for (EV6), with a lower bound B on the constant coefficient
and a reserve r on the part above the retained radial modes. -/
def selfLQBlock (A P Z D L B r : ℝ) : Prop :=
  0 < B ∧ B ≤ L ∧ 0 < r ∧ L + r ≤ D ∧ L < Z ∧ B ≤ A - P ^ 2 / (Z - L)

end HarmonicMap
