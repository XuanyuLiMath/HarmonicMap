module

public import HarmonicMap.SixSphere.SelfHJOdd
public import HarmonicMap.SixSphere.SelfHDComparison
import Mathlib.Tactic.Linarith

/-!
# Joining the mixed rotation and the odd integrals

III.5H.1 of `main.tex`. Keep the even mean and both even adjacent pairs.
The rotation spends the two high tails and the quadratic charges once.
-/

public section

namespace HarmonicMap

/-- Combine the odd comparison and the estimate on the mixed term from (4G.1). -/
theorem self_hj_pair_merge
    {C L A O T Y U W R B D N K H E J F Z G M V S P Q X Z₁ Z₂ Z₃ H₁ : ℝ}
    (hd : C + L + A + O + T + 2.13 * Y - (U + 5 * W) ≤ R)
    (ho : U + 5 * W + B + D + 10.81 * N + 15 * K ≤
      O + T + H + E + J + F + Z + G + M + V + S)
    (hp : |P - F| ≤ 10.81 * N + 0.42 * Q + 2.13 * Y)
    (hx : B + D = X + Z₁ + Z₂ + Z₃) (hh : H = H₁) :
    C + L + A - 0.42 * Q + (X + 15 * K) ≤
      R + H₁ + E + J + P + Z + G + M + V + S - Z₁ - Z₂ - Z₃ := by
  linarith only [hd, ho, (abs_le.mp hp).1, hx, hh]

end HarmonicMap
