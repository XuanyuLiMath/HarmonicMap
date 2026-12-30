module

public import HarmonicMap.Defs.SelfZonal

/-!
# Tridiagonal entries of the weak radial forms

III.4A.2–3, `main.tex` lines 13708–13819. In the even form
the degree-two derivative projection contributes to two successive
diagonal entries and their common off-diagonal. The odd form
includes the subtraction in (WH0).
-/

@[expose] public section

namespace HarmonicMap

/-- Round eigenvalue in degree `j` on the six-sphere. -/
noncomputable def selfWRLambda (j : ℕ) : ℝ := (j : ℝ) * (j + 5)

/-- Upper coefficient of the square of the height. -/
noncomputable def selfWRC (j : ℕ) : ℝ := selfZonalC j * selfZonalC (j + 1)

/-- Even diagonal after reserving ten on the higher modes. -/
noncomputable def selfWREvenD (j : ℕ) : ℝ :=
  6.3536 * selfZonalT j + 0.7789 * selfWRLambda j - 89.74 + 42.45 * selfZonalM j -
    (if 4 ≤ j then 10 else 0) +
    (if j = 2 then 1.14 / 14 * (112 / 11) ^ 2 else 0) +
    (if j = 4 then 1.14 / 14 * (18 * selfWRC 2) ^ 2 else 0)

/-- Negative of the upper even entry, including the projection square. -/
noncomputable def selfWREvenB (j : ℕ) : ℝ :=
  (6.3536 * (j : ℝ) * (j + 7) - 42.45 +
    if j = 2 then 1.14 / 14 * (112 / 11) * 18 else 0) * selfWRC j

/-- Lower pivots after reserving a further 18.9 from degree four onwards. -/
noncomputable def selfWREvenP : ℕ → ℝ
  | 2 => 3.75
  | 4 => 47
  | 6 => 143
  | 8 => 261
  | 10 => 395
  | j => 2.5 * selfWRLambda j

/-- Odd diagonal after subtracting the desired lower bound. -/
noncomputable def selfWROddD (τ : ℝ) (j : ℕ) : ℝ :=
  7.0376 * selfZonalT j + 0.6763 * selfWRLambda j - 89.74 + 42.45 * selfZonalM j -
    37 - 18 * τ + 28 * τ * selfZonalM j

/-- Negative of the upper odd entry. -/
noncomputable def selfWROddB (τ : ℝ) (j : ℕ) : ℝ :=
  (7.0376 * (j : ℝ) * (j + 7) - 42.45 - 28 * τ) * selfWRC j

/-- Lower pivots for the odd form at the two endpoints. -/
noncomputable def selfWROddP (τ : ℝ) : ℕ → ℝ
  | 3 => 0
  | 5 => 88 + 2 * τ
  | 7 => 193 + 3 * τ
  | 9 => 324 + 3 * τ
  | 11 => 462 + 3 * τ
  | j => 2.45 * selfWRLambda j

end HarmonicMap
