module

public import HarmonicMap.Defs.SelfWR

/-!
# Rows of the basic weak radial form

III.4A.1–3, `main.tex` lines 13665–13819. A row includes
the product with the next mode of the same parity. The lower
part of its diagonal cancels against the preceding row.
-/

@[expose] public section

namespace HarmonicMap

/-- The signed row before adding any exceptional low-degree squares. -/
noncomputable def selfWRBand (A B C E : ℝ) (F : ℕ → ℝ) (j : ℕ) : ℝ :=
  (A * selfZonalT j + C * selfWRLambda j - E + B * selfZonalM j) * F j ^ 2 -
    2 * ((A * (j : ℝ) * (j + 7) - B) * selfWRC j) * F j * F (j + 2)

/-- The contribution to the diagonal from the preceding mode. -/
noncomputable def selfWRLower (A B : ℝ) (F : ℕ → ℝ) (j : ℕ) : ℝ :=
  (A * ((j : ℝ) + 5) ^ 2 + B) * selfZonalLower j ^ 2 * F j ^ 2

end HarmonicMap
