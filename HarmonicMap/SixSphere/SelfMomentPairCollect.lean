module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Cancellation of the high, weak and reflection-odd costs

III.3E.5–6, `main.tex` lines 13404–13455. The degree-four
mass splits into three parts before applying the weak and
strong even-angular bounds. The last signed inequality retains
the reflection-even strong pairings.
-/

public section

namespace HarmonicMap

/-- Sum the signed pairings and costs of the three target and reflection blocks. -/
theorem self_moment_pair_collect
    {β m A43w upper tail strong weak O₂s O₂w W₃ O₃s W₃w E₄s O₄s W₄ : ℝ}
    {fifth higher A01 A21 A21w A23 A23o A23w A43 A43o : ℝ}
    (hc : β ^ 2 * (tail + 6.72 * (O₂s + O₂w) + (strong + weak)) +
      (10 * (W₃ + O₃s) + 6 * (1 - m) * W₃w + fifth + higher) ≤ upper)
    (ht : (16.1 + 6 * m) * (β ^ 2 * (E₄s + O₄s + W₄)) ≤
      β ^ 2 * tail + fifth + higher +
        β * (A01 + (A21 + A21w) + (A23 + A23o + A23w) + (A43 + A43o + A43w)))
    (he : 0 ≤ β ^ 2 * (6.72 * O₂s) + 10 * O₃s +
      (16.1 + 6 * m) * (β ^ 2 * O₄s) - β * (A23o + A43o))
    {l : ℝ} (hw : -(0.023 * l) ≤ β ^ 2 * (6.72 * O₂w + weak) + 6 * (1 - m) * W₃w +
      (16.1 + 6 * m) * (β ^ 2 * W₄) - β * (A21w + A23w + A43w)) :
    β ^ 2 * strong + 10 * W₃ + (16.1 + 6 * m) * (β ^ 2 * E₄s) -
      β * (A01 + A21 + A23 + A43) ≤ upper + 0.023 * l := by
  linarith only [hc, ht, he, hw]

end HarmonicMap
