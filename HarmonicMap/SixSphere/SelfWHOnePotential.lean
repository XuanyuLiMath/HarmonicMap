module

public import HarmonicMap.SixSphere.SelfWRPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Potential and derivative bounds in angular degree one

III.4F.1, (WH4) of `main.tex` lines 15580–15620. Use (4A.1) for both
potentials. For the full spherical differential the quadratic derivative
coefficient is bounded below by the tangent at squared radius 0.30.
-/

public section

namespace HarmonicMap

/-- The two pairs of pointwise lower bounds used in the parity comparisons. -/
theorem self_wh_one_potential (z : ℝ) (hz : 0 < 1 - z ^ 2) :
    let s := 1 - z ^ 2
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let B := selfWRBc + 1.14 * s
    (-18.22 - 2.55 * s) ≤ selfWRPotential z + 5 * A ∧
      6.3536 + 1.14 * s + 0.7789 / s ≤ B + selfWRSigma / s ∧
      7.0376 * s + 0.6763 ≤ s * B + selfWRSigma ∧
      -58.24 + 8.25 * z ^ 2 ≤ selfWRPotential z + 5 * A - 5 * B := by
  intro s A B
  have hb : 6.3536 ≤ selfWRBc := by norm_num [selfWRBc]
  have hσ : 0.7789 ≤ selfWRSigma := by norm_num [selfWRSigma]
  have hs : 0 ≤ s := hz.le
  refine ⟨?_, add_le_add (add_le_add hb le_rfl) (div_le_div_of_nonneg_right hσ hs), ?_, ?_⟩
  · unfold A s
    linarith only [self_wr_point hz]
  · unfold B
    linarith only [mul_le_mul_of_nonneg_left hb hs, hσ, sq_nonneg (s - 0.30)]
  · unfold A B s selfWRBc
    linarith only [self_wr_point hz]

end HarmonicMap
