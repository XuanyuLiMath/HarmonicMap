module

public import HarmonicMap.Defs.SelfAW
public import HarmonicMap.Defs.SelfWHSix
import Mathlib.Tactic.Ring

/-!
# Expansion of the odd source in (WH6)

III.4F.2 of `main.tex`, lines 15657–15686. The common rotation
term cancels between the two coefficients of (4C.4). Splitting
the translation term of (4C.5) by the two weak moments leaves
four products of strong and weak moments.
-/

public section

namespace HarmonicMap

/-- The four scalar coefficients of the odd source, with weak shifted mean Y/10. -/
theorem self_wh_six_expand_odd (r b v β Y : ℝ) :
    let x := 1 - r ^ 2
    let P := v + (2.625 * x - 0.575) * b
    let j := 0.74 * b - 4.25 * v
    let J := selfWJCoeffB r * b + selfWJCoeffV r * v
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    J * selfWRSixF β Y x + 2 * r * (selfAWC 0 β Y x - selfAWC 6 β Y x) * P +
      selfWHSixL r h K * j =
      β * (selfWHSixOBB r * b) + Y / 10 * (selfWHSixOBV r * b) +
      β * (selfWHSixOVB r * v) + Y / 10 * (selfWHSixOVV r * v) := by
  intro x P j J h K
  let t := 2.625 * x - 0.575
  let N := (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * r ^ 2
  have hf : selfWRSixF β Y x = Y / 10 + t * β := by
    unfold selfWRSixF t
    ring
  have hc : selfAWC 0 β Y x - selfAWC 6 β Y x = -24 * N * K := by
    unfold selfAWC x N K
    ring
  have hl : selfWHSixL r h K =
      β * selfWHSixL r 0.69 0.45 + Y / 10 * selfWHSixL r (-3.5) 1.5 := by
    unfold selfWHSixL h K
    ring
  rw [hf, hc, hl]
  dsimp only [selfWHSixOBB, selfWHSixOBV, selfWHSixOVB, selfWHSixOVV, P, j, J, K, t, x, N]
  generalize 2.625 * (1 - r ^ 2) - 0.575 = T
  generalize (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * r ^ 2 = M
  ring

end HarmonicMap
