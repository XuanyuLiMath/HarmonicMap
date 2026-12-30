module

public import HarmonicMap.Defs.SelfWRDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A lower bound for the signed weak diagonal

III.4C.2, (4C.2) of `main.tex`. The radial and angular derivative
coefficients are nonnegative. Only the potential and the parity
pairing need a correction before summation under the height integral.
-/

public section

namespace HarmonicMap

/-- The same nonnegative correction controls every positive angular degree. -/
theorem self_aw_diagonal_bound (n : ℕ) (z W k d y v : ℝ) (hz : 0 < 1 - z ^ 2) :
    let s := 1 - z ^ 2
    let B := selfWRBc + 1.14 * s
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let N := (|selfWRPotential z - W - 2.625 - 2.15| + |k|) * (y ^ 2 + v ^ 2)
    0 ≤ N ∧ 0 ≤ ((B + selfWRSigma / s) * d ^ 2 +
      (selfWRPotential z + ((n : ℝ) + 1) * ((n : ℝ) + 5) * (A + selfWRSigma / s) -
        W - 2.625 - 2.15) * y ^ 2 + k * ((y ^ 2 - v ^ 2) / 4)) + N := by
  intro s B A N
  refine ⟨by unfold N; positivity, ?_⟩
  have hc : 0 ≤ selfWRBc := by norm_num [selfWRBc]
  have hσ : 0 ≤ selfWRSigma / s := div_nonneg (by norm_num [selfWRSigma]) hz.le
  have hB : 0 ≤ B := add_nonneg hc (mul_nonneg (by norm_num) hz.le)
  have hA : 0 ≤ A := by unfold A; linarith only [hz]
  have hd : 0 ≤ (B + selfWRSigma / s) * d ^ 2 := mul_nonneg (add_nonneg hB hσ) (sq_nonneg _)
  have hn : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 5) * (A + selfWRSigma / s) * y ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg hA hσ)) (sq_nonneg _)
  let q := selfWRPotential z - W - 2.625 - 2.15
  have hy : 0 ≤ q + |q| + |k| + k / 4 := by
    linarith only [neg_le_abs q, neg_le_abs k, abs_nonneg k]
  have hv : 0 ≤ |q| + |k| - k / 4 := by
    linarith only [abs_nonneg q, abs_nonneg k, le_abs_self k]
  unfold N
  unfold q at hy hv
  linarith only [hd, hn, mul_nonneg hy (sq_nonneg y), mul_nonneg hv (sq_nonneg v)]

end HarmonicMap
