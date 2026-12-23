module

public import HarmonicMap.Defs.SixSphereExterior

/-!
# II.A.2: the strain inequality

`main.tex` lines 2714–2829 and II.1.1, equation (E.2). **Shared with Part III:** `k ≥ 6` is allowed,
and for `k = 6` the first row times `9/4` and the second row are equation (7) of chapter 1
(lines 4489–4494).
-/

@[expose] public section

namespace HarmonicMap

/-- **(E.2).** Stability of a link `u : S⁶ → S^k`, `k ≥ 6`, for the tensor test `T P` with
`T = a |∇u| I - Q / |∇u|`, `a = 2/3` and `a = 7/15`. Here `j = k - 6`, `I₂ = ∫ |∇u|⁴`,
`Z = ∫ |S'|²` and `U = ∫ |S'|² / |∇u|²`. The proof contains the derivative estimate (E.A5), with two
polynomial inequalities on `[0, 1]`. -/
theorem strain_inequality {k : ℕ} (hk : 6 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u) :
    (7 / 27 + 11 / 81 * ((k : ℝ) - 6)) * energySq u
        + (20 / 9 + 10 / 27 * ((k : ℝ) - 6)) * stressMass u + 15 / 4 * stressRatio u
      ≤ (355 / 72 + 25 / 27 * ((k : ℝ) - 6)) * linkEnergy u ∧
    362 / 375 * stressMass u + 15 / 4 * stressRatio u
        + ((k : ℝ) - 6) * (7 / 15) ^ 2 * (11 / 36 * energySq u + 5 / 6 * stressMass u)
      ≤ (243 / 200 + 25 / 12 * ((k : ℝ) - 6) * (7 / 15) ^ 2) * linkEnergy u := by
  sorry

end HarmonicMap
