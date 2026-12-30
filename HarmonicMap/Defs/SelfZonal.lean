module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Orthonormal zonal coordinates for the six-sphere

III.2D.3, `main.tex` lines 11662–11776. Use the three-term recurrence
with positive outer coefficients. In each two-step difference the
coefficient of a missing term vanishes.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- The upper entry of multiplication by signed height on the zonal modes. -/
noncomputable def selfZonalC (j : ℕ) : ℝ :=
  Real.sqrt (((j + 1 : ℝ) * (j + 5)) / ((2 * j + 5) * (2 * j + 7)))

/-- The unit zonal polynomials as real functions of signed height. -/
noncomputable def selfZonal : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t / selfZonalC 0
  | j + 2, t => (t * selfZonal (j + 1) t - selfZonalC j * selfZonal j t) / selfZonalC (j + 1)

/-- A scalar zonal coefficient in the signed height law. -/
noncomputable def selfZonalCoeff (ν : Measure ℝ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ t, selfZonal j t * f t ∂ν

/-- Positive diagonal factor in the first expansion. -/
noncomputable def selfZonalA (j : ℕ) : ℝ :=
  Real.sqrt (((j + 3 : ℝ) * (j + 4)) / ((2 * j + 3) * (2 * j + 5)))

/-- Two-step factor in the first expansion, zero in degrees zero and one. -/
noncomputable def selfZonalD (j : ℕ) : ℝ :=
  Real.sqrt (((j : ℝ) * (j - 1 : ℝ)) / ((2 * j + 1) * (2 * j + 3)))

/-- The signed two-step difference h in (2D.4). -/
noncomputable def selfZonalH (F : ℕ → ℝ) (j : ℕ) : ℝ :=
  selfZonalA j * F j - selfZonalD j * F (j - 2)

/-- The lower entry of multiplication by signed height, zero on constants. -/
noncomputable def selfZonalLower : ℕ → ℝ
  | 0 => 0
  | j + 1 => selfZonalC j

/-- Diagonal entry of multiplication by squared height. -/
noncomputable def selfZonalM (j : ℕ) : ℝ :=
  selfZonalLower j ^ 2 + selfZonalC j ^ 2

/-- Diagonal entry of the radial derivative form. -/
noncomputable def selfZonalT (j : ℕ) : ℝ :=
  let L := (j : ℝ) * (j + 5)
  L - 1 - (L - 7) * selfZonalM j

/-- Absolute value of the entry two degrees above the diagonal. -/
noncomputable def selfZonalU (j : ℕ) : ℝ :=
  (j : ℝ) * (j + 7) * selfZonalC j * selfZonalC (j + 1)

/-- The row combination in the second expansion, (2D.5). -/
noncomputable def selfZonalRow (F : ℕ → ℝ) (j : ℕ) : ℝ :=
  selfZonalT j * F j - selfZonalU (j - 2) * F (j - 2) - selfZonalU j * F (j + 2)

end HarmonicMap
