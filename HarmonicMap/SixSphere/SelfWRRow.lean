module

public import HarmonicMap.Defs.SelfWRBand
public import HarmonicMap.SixSphere.SelfZonalBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One row of the tridiagonal identity

III.4A.1, `main.tex` lines 13682–13707. Expand the squares
of the height product and the weighted derivative at the same
intermediate degree.
-/

public section

namespace HarmonicMap

private theorem wr_diagonal (j : ℕ) :
    selfZonalT j = (j : ℝ) ^ 2 * selfZonalC j ^ 2 +
      ((j : ℝ) + 5) ^ 2 * selfZonalLower j ^ 2 := by
  cases j with
  | zero => norm_num [selfZonalT, selfZonalM, selfZonalLower, self_zonal_c_sq]
  | succ j =>
    simp only [selfZonalT, selfZonalM, selfZonalLower, self_zonal_c_sq]
    push_cast
    rw [show 2 * ((j : ℝ) + 1) + 5 = 2 * j + 7 by ring,
      show 2 * ((j : ℝ) + 1) + 7 = 2 * j + 9 by ring]
    field_simp
    ring

/-- The two boundary terms telescope on each parity. -/
theorem self_wr_row (A B C E : ℝ) (F D Z : ℕ → ℝ)
    (hD : ∀ i, D i = ((i : ℝ) + 6) * selfZonalC i * F (i + 1) +
      (1 - (i : ℝ)) * selfZonalLower i * F (i - 1))
    (hZ : ∀ i, Z i = selfZonalC i * F (i + 1) + selfZonalLower i * F (i - 1)) (j : ℕ) :
    selfWRBand A B C E F j =
      A * D (j + 1) ^ 2 + B * Z (j + 1) ^ 2 +
        C * (selfWRLambda j * F j ^ 2) - E * F j ^ 2 +
        (selfWRLower A B F j - selfWRLower A B F (j + 2)) := by
  rw [selfWRBand, wr_diagonal, hD, hZ, Nat.succ_sub_one]
  simp only [selfWRLower, selfZonalM, selfWRC, selfZonalLower]
  push_cast
  ring

end HarmonicMap
