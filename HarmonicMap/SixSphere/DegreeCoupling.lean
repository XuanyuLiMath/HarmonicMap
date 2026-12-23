module

public import HarmonicMap.Defs.SixSphereHarmonics

/-!
# II.B.1: multiplication by `|V|²` between harmonic degrees

`main.tex` lines 2883–2996. Used by II.4.2, II.5.3 and II.D.3. The moment formulas (E.L) behind it
are restated in Part III (lines 4838–4850).
-/

@[expose] public section

namespace HarmonicMap

/-- **(E.PL), (E.Q), (E.27) and the lower bound for `θ`.** For a link `u : S⁶ → S^k`, `s > 0` and
`t > 0`, the pairings satisfy `|N_j| ≤ (X / 4) √(q_j q_{j+2})` and `M_j ≤ 2 j q_j / (2 j + 7)` for
`j ≥ 2`; at degree two `N_2² ≤ q_2 q_4 (.098 d + .036 + (.146 + .056 (X - 2)) θ)`; `θ ≥ 0`; and
`θ ≥ 1 - 5 √(d / 6)` when `q_2 ≠ 0`. The second bound is (E.Q) with `θ_j ≥ 0`. -/
theorem degree_coupling {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (∀ j, 2 ≤ j → |(sixHarmonics u x).N j|
      ≤ x 0 / 4 * √((sixHarmonics u x).q j * (sixHarmonics u x).q (j + 2))) ∧
    (∀ j, 2 ≤ j → (sixHarmonics u x).M j
      ≤ 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * (sixHarmonics u x).q j) ∧
    (sixHarmonics u x).N 2 ^ 2 ≤ (sixHarmonics u x).q 2 * (sixHarmonics u x).q 4
      * (0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * (sixHarmonics u x).θ) ∧
    0 ≤ (sixHarmonics u x).θ ∧
    ((sixHarmonics u x).q 2 ≠ 0 → 1 - 5 * √(spread x / 6) ≤ (sixHarmonics u x).θ) := by
  sorry

end HarmonicMap
