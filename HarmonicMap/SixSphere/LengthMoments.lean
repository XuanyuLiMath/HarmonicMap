module

public import HarmonicMap.Defs.SixSphereMoments

/-!
# II.C: the length of the first harmonic

`main.tex` lines 3447–3726. These statements are about seven numbers `x_i ≥ 0` with `∑ x_i = 7`; no
link is involved. `inverseMomentConstant_table` is the table after (E.IM) (II.C.1), and
`lengthVariance_le` is (E.V) (II.C.2). Used by II.4.1, II.5.3 and II.D.3.
-/

@[expose] public section

namespace HarmonicMap

/-- **II.C.1, the table after (E.IM)** (`main.tex` lines 3519–3530): admissible constants `C` in
(E.ID) on six ranges of `x` and `s`. -/
theorem inverseMomentConstant_table {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    {s : ℝ} :
    ((∀ i, x i ≤ 2.6) → spread x ≤ 1.35 → 0.759 ≤ s → IsInverseMomentConstant s x 0.17) ∧
    (spread x ≤ 0.40 → 0.797 ≤ s → IsInverseMomentConstant s x 0.10) ∧
    (spread x ≤ 0.20 → 0.84 ≤ s → IsInverseMomentConstant s x 0.09) ∧
    ((∀ i, x i ≤ 1.95) → spread x ≤ 0.20 → 0.955 ≤ s → IsInverseMomentConstant s x 0.082) ∧
    ((∀ i, 0.16 ≤ x i ∧ x i ≤ 1.84) → spread x ≤ 0.1176 → 0.9769 ≤ s →
      IsInverseMomentConstant s x 0.078) ∧
    ((∀ i, 0.307 ≤ x i ∧ x i ≤ 1.693) → spread x ≤ 0.08 → 0.9769 ≤ s →
      IsInverseMomentConstant s x 0.074) := by
  sorry

/-- **II.C.2, (E.V)** (`main.tex` lines 3573–3585): the variance of `(φ - r)²`. -/
theorem lengthVariance_le {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hX : ∀ i, x i ≤ 2.6) (hd : spread x ≤ 1.35) :
    (∀ r, 0.85 ≤ r → r ≤ 1 → lengthVariance x r ≤ 0.018 * spread x) ∧
    (∀ r, 0.85 ≤ r → r ≤ 1 → spread x ≤ 0.20 → lengthVariance x r ≤ 0.017 * spread x) ∧
    (∀ r, 0.90 ≤ r → r ≤ 1 → spread x ≤ 0.1176 → lengthVariance x r ≤ 0.0136 * spread x) ∧
    (spread x ≤ 0.1176 → lengthVariance x 1 ≤ 0.0126 * spread x) := by
  sorry

end HarmonicMap
