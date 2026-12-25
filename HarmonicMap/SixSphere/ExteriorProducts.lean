module

public import HarmonicMap.SixSphere.ExteriorCurrent
public import HarmonicMap.SixSphere.ExteriorDegree
public import HarmonicMap.SixSphere.ExteriorGap
public import HarmonicMap.SixSphere.ExteriorIdentities

/-!
# II.B.3: two differential identities and exterior products

`main.tex` lines 3127–3295: (E.D), (E.PE), (E.PE2), (E.CT), (E.ZD) and (E.PD). Used by II.3.2,
II.3.4, II.5.2–II.5.3 and II.D.
-/

open MeasureTheory Metric

@[expose] public section

namespace HarmonicMap

/-- **II.B.3.** For a harmonic link `u : S⁶ → S^k` with `s > 0` and `t = E - 6 > 0`, in this order:
the two identities (E.D); the bound (E.PE) for the even exterior product; the relations (E.PE2) and
(E.CT) at degree two; (E.ZD) at degree four and the bound for `D'_j`, `j ≥ 4`; and (E.PD). -/
theorem exterior_product_estimates {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (currentDefect u = (linkEnergy u - 6) + 6 * (1 - firstHarmonicMass u) ^ 2
      + 21 / 4 * (firstHarmonicMass u ^ 2 * spread x)
      + 75 / 2 * firstHarmonicMass u * (1 - firstHarmonicMass u)
      - 25 / 4 * wedgeMass u - 3 * currentLoss u - 25 / 4 * transposeExcess u) ∧
    (currentLoss u = firstHarmonicMass u * (linkEnergy u - 6) * (sixHarmonics u x).kE
      - firstHarmonicMass u * (linkEnergy u - 6) + wedgeDefect u) ∧
    ((∑' i : ℕ, ((36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
        - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
        - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i)))
      - 26.25 * evenContractionMass u
      ≤ (31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u) ∧
    (9 * (loweredWedgeMass u + loweredMass u 2)
      = 2 * (sixHarmonics u x).θ * degreeMass u 2 + transposeMass u 2 + 7 * loweredMass u 2
        - 11 * raisedMass u 2) ∧
    (loweredWedgeMass u
      ≤ 4 / 9 * (sixHarmonics u x).θ * degreeMass u 2 - 2 / 7 * loweredMass u 2) ∧
    (loweredMass u 2 ≤ 4 / 3 * (sixHarmonics u x).θ * degreeMass u 2) ∧
    (contractionCost u 4 ≤ (0.20 * x 0 + 5.90 * (sixHarmonics u x).θ₄) * degreeMass u 4) ∧
    (∀ i : ℕ, contractionCost u (2 * i + 4) ≤ 17 / 8 * x 0 * degreeMass u (2 * i + 4)) ∧
    ((∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖evenPart u ξ - sphereAverage u‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
      - loweredWedgeMass u - loweredMass u 2
      - (evenContractionMass u - firstHarmonicMass (evenContraction u))
      ≤ wedgeDefect u / (18 * firstHarmonicMass u)) :=
  ⟨currentDefect_eq hu hharm hF hs, currentLoss_eq hu hs ht, series_current_le hu hharm hF hs,
    nine_mul_lowered_two hs ht, loweredWedgeMass_le hF hs ht, loweredMass_two_le hF hs ht,
    contractionCost_four_le hF hs ht, contractionCost_le hF hs, exterior_tail_le hu hs⟩

end HarmonicMap
