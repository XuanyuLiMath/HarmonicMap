module

public import HarmonicMap.Defs.SixSphereExterior
public import HarmonicMap.Defs.SixSphereMoments

/-!
# II.B.5: inverting the angular weight

`main.tex` lines 3333–3445: (E.INV), (E.ID), (E.PM) and (E.EM2). Used by II.3.4, II.5.2 and II.D.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- **II.B.5.** For a harmonic link with `s > 0`, `t > 0` and `d ≤ 1.35` (so at least three `x_i`
are positive), in this order: the bounds for `a_*` in (E.INV); the two estimates (E.ID)
for every `C` with `IsInverseMomentConstant s x C`; (E.PM) for every unit target vector `e₀`
and every real `a`, with `j_* = ∫ (V · u) u`; the same estimate with `a = 0` for an arbitrary linear
map `L` in place of `V` (`main.tex` lines 3420–3422; used in II.5.2 and II.D); and (E.EM2). -/
theorem angular_inverse_estimates {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hd : spread x ≤ 1.35) :
    (√(firstHarmonicMass u) / lengthMean x ≤ lengthWeight (firstHarmonicMass u) x ∧
      lengthWeight (firstHarmonicMass u) x
        ≤ √(firstHarmonicMass u * (1 + 2 * spread x / 9))) ∧
    (∀ C, IsInverseMomentConstant (firstHarmonicMass u) x C →
      (∫ ξ, ‖weightedOdd u ξ - lengthWeight (firstHarmonicMass u) x • normalizedHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
        ≤ firstHarmonicMass u * C * (angularDefect u x + 18 * cubicTail u)) ∧
      evenContractionMass u ≤ C * (angularDefect u x + 18 * cubicTail u)) ∧
    (∀ e₀ : EuclideanSpace ℝ (Fin (k + 1)), ‖e₀‖ = 1 → ∀ a : ℝ,
      ⟪e₀, (∫ ξ, ⟪normalizedHarmonic u ξ, u ξ⟫ • u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        - √(firstHarmonicMass u) • sphereAverage u - a • weightedEvenMean u⟫ ^ 2
      ≤ ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - ⟪sphereAverage u, e₀⟫ ^ 2)
        * ((∫ ξ, ‖a • normalizedHarmonic u ξ - weightedOdd u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - (√(firstHarmonicMass u) - a * lengthMean x) ^ 2)) ∧
    (∀ L : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
      ∀ e₀ : EuclideanSpace ℝ (Fin (k + 1)), ‖e₀‖ = 1 →
      ⟪e₀, (∫ ξ, ⟪L ξ, u ξ⟫ • u ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        - (∫ ξ, ⟪L ξ, oddPart u ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          • sphereAverage u⟫ ^ 2
      ≤ ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - ⟪sphereAverage u, e₀⟫ ^ 2)
        * ((∫ ξ, ‖L ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
          - (∫ ξ, ⟪L ξ, oddPart u ξ⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))) ^ 2)) ∧
    14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 21 * lengthVariance x 1 * (sixHarmonics u x).U := by
  sorry

end HarmonicMap
