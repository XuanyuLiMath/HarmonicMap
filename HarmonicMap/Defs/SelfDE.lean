module

public import HarmonicMap.Defs.Harmonics

/-!
# The retained even-degree contribution in (DE)

III.3A.1, `main.tex` lines 11807–11834. The mass sequence, off-diagonal
moment and signed pairing use a common normalization. The input θ is the
relative concentration, so the corresponding absolute moment is θ n₂.
-/

@[expose] public section

namespace HarmonicMap

/-- The even cost ℒ, with the signed coupling between degrees two and four. -/
noncomputable def selfDECost (H θ off pair : ℝ) (n : ℕ → ℝ) : ℝ :=
  let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
  (10.927 - 10 * H) * n 2 + 6.47 * (θ * n 2) + 1.2 * 0.8782093 * off +
  (12 * H + 10.5) * n 4 + (42 * H + 5.5) * n 6 +
  (∑' i : ℕ, (0.92 * sphericalEigenvalue 6 (2 * i + 8) - 33) * n (2 * i + 8)) -
  (2 * J / 1.9) * pair - 12.51 * Real.sqrt (n 4 * n 6) - 10 * Real.sqrt (n 6 * n 8) -
  0.18 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) *
    Real.sqrt (n (2 * i + 8) * n (2 * i + 8 + 2)))

/-- The height H₀' of the unshifted trial used in (3A.1). -/
noncomputable def selfDEHeight (z w d : ℝ) : ℝ :=
  let a : ℝ := 0.59
  let T := 2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a)
  let t := z / (1 + w)
  let g := t / (1 - 8 * t / 27)
  let L := 13.5 + 30 * a ^ 2
  let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * (w + z / 18) + T * d
    + 4 * g / (1 - 13 * z / 54)) / 18
  0.68 * B + 0.36 * d / 18

end HarmonicMap
