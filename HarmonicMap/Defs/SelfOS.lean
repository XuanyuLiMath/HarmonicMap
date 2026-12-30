module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# Odd potentials after the change of radial derivative

III.5F.1–2 of `main.tex`. The two rows of (5F.2) share the
derivative numerator. The symmetric row includes the additional
linear term m' in U. All arguments are radii.
-/

@[expose] public section

namespace HarmonicMap

/-- Weight B from the angular derivative. -/
noncomputable def selfOSB (r : ℝ) : ℝ := 6.3536 + 1.14 * r ^ 2

/-- The shift already present in (AK1). -/
noncomputable def selfOSNu (r : ℝ) : ℝ := 0.8875 - 0.30 * (1 - r) ^ 2

/-- The part of the potential common to both (AK1) rows. -/
noncomputable def selfOSPhi (r : ℝ) : ℝ :=
  0.2374 - 3.033 * (1 - r) + (1 - r) ^ 2 *
    (6.065 - 8.278 * r + 12.897 * r ^ 2 + 0.473 * r ^ 3 + 3.733 * r ^ 4)

/-- The shift for the skew component. -/
noncomputable def selfONEta (r : ℝ) : ℝ := 1 + 0.4 * (1 - r ^ 2)

/-- The additional symmetric coefficient m' in (5F.3). -/
noncomputable def selfOSM (r : ℝ) : ℝ := 1.5 - 4 * r ^ 2 + 4.4 * r ^ 4

/-- First shifted numerator of the skew row. -/
noncomputable def selfONB (r : ℝ) : ℝ :=
  -398.0275 + 103.785 * r + 335.986975 * r ^ 2 - 9.435 * r ^ 3 +
    218.23935 * r ^ 4 - 5.206725 * r ^ 6

/-- Second shifted numerator of the skew row. -/
noncomputable def selfONV (r : ℝ) : ℝ :=
  -193.6 - 596.0625 * r + 187.11625 * r ^ 2 + 54.1875 * r ^ 3 +
    96.52075 * r ^ 4 + 0.2805 * r ^ 6

/-- First shifted numerator of the symmetric row. -/
noncomputable def selfOSCB (r : ℝ) : ℝ :=
  166.2275 - 18.186975 * r ^ 2 - 301.43935 * r ^ 4 + 0.406725 * r ^ 6

/-- Second shifted numerator of the symmetric row. -/
noncomputable def selfOSCV (r : ℝ) : ℝ :=
  -1.6 + 11.28375 * r ^ 2 - 83.72075 * r ^ 4 - 0.2805 * r ^ 6

/-- Skew coefficient Z of the mixed derivative in (5F.2). -/
noncomputable def selfONZ (r : ℝ) : ℝ :=
  selfOSB r * (selfOSNu r - selfONEta r) +
    0.030 / 240 * (selfONB r * (2 * (19 - 6 * r ^ 2)) + selfONV r * 32 / 14)

/-- Symmetric mixed derivative coefficient U, including m'. -/
noncomputable def selfOSU (r : ℝ) : ℝ :=
  selfOSB r * (selfOSNu r - 1) +
    0.014 / 144 * (selfOSCB r * (2 * (19 - 6 * r ^ 2)) + selfOSCV r * 32 / 14) + selfOSM r

/-- Radius derivative of the skew coefficient. -/
noncomputable def selfONZ' (r : ℝ) : ℝ :=
  23155077 / 5600000 + 2190217307 / 560000000 * r + 1676601 / 1120000 * r ^ 2 +
    94392733 / 35000000 * r ^ 3 + 5661 / 80000 * r ^ 4 - 9462051 / 4480000 * r ^ 5 +
    624807 / 10000000 * r ^ 7

/-- Radius derivative of the symmetric coefficient. -/
noncomputable def selfOSU' (r : ℝ) : ℝ :=
  11913 / 3125 - 3184773769 / 240000000 * r + 513 / 250 * r ^ 2 +
    530453267 / 45000000 * r ^ 3 + 1355979 / 640000 * r ^ 5 - 37961 / 10000000 * r ^ 7

/-- Left side of (ON). -/
noncomputable def selfONPotential (r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  12 * r - 0.734 + (9 * r ^ 2 - 6 + 2 * selfONEta r * x) * selfONZ r -
    r * x * selfONZ' r + x * selfOSB r * (selfOSNu r - selfONEta r) ^ 2 -
    0.030 / 240 * (selfONB r ^ 2 + selfONV r ^ 2 / 14)

/-- Potential V* in (5F.3). -/
noncomputable def selfOSPotential (r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  selfOSPhi r + 0.60 * r * x + (7 * r ^ 2 - 4) * selfOSU r - r * x * selfOSU' r +
    x * selfOSB r * (selfOSNu r - 1) ^ 2 - 0.3125 * x * selfOSM r ^ 2 -
    0.014 / 144 * (selfOSCB r ^ 2 + selfOSCV r ^ 2 / 14)

end HarmonicMap
