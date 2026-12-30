module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coefficients of the angular-one and angular-three block

III.3B.1 and III.3B.3, `main.tex` lines 12163–12199 and 12285–12309. Restore the
two squared masses after lowering. The degree-one weighted term keeps
its exact coefficient β₃ for the diagonal in (RE6).
-/

public section

namespace HarmonicMap

/-- The second matrix in (3B.1), with the signed diagonal weight retained. -/
theorem self_odd_even_scalar {m N Z d c R U q : ℝ} (hm : 0 ≤ m) (hN : 0 ≤ N)
    (hZ : 0 ≤ Z) (hd : -(2.416 * m) * N ≤ d) (hc : c ^ 2 ≤ N * (5.25 * m ^ 2 * Z))
    (hU : 2 / 231 * U = N + 27 / 8 * Z)
    (hq : 13 * (2 / 231 * q) =
      6 * (11.5 * (2 * Z - (N + 27 / 8 * Z) / 7) - 18 * (d - c / 2 + 19 / 16 * R))) :
    let a := Real.sqrt (231 / 2 * (27 / 8 * Z))
    let b := Real.sqrt (231 / 2 * N)
    U = a ^ 2 + b ^ 2 ∧
      q ≤ 2.39 * a ^ 2 - 38 / 13 * (231 / 2 * (27 / 8 * R)) +
        2 * 2.61 * m * a * b + (20.1 * m - 0.757) * b ^ 2 := by
  intro a b
  have ha : a ^ 2 = 231 / 2 * (27 / 8 * Z) := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = 231 / 2 * N := Real.sq_sqrt (by positivity)
  have hcross : 54 * c ≤ 13 * (2 / 231 * (2 * 2.61 * m * a * b)) := by
    apply le_of_sq_le_sq _ (by unfold a b; positivity)
    simp only [mul_pow, ha, hb]
    linarith only [hc, sq_nonneg c]
  rw [ha, hb]
  constructor
  · linarith only [hU]
  · linarith only [hq, hd, hcross, hN, hZ, mul_nonneg hm hN]

end HarmonicMap
