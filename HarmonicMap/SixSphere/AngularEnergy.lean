module

public import HarmonicMap.Defs.SixSphereExterior

/-!
# II.B.4: angular energy and the linear projection

`main.tex` lines 3297–3331: (E.AP) and (E.D1). Used by II.3.4, II.5.2 and II.D.2–II.D.3.
-/

open MeasureTheory Metric

@[expose] public section

namespace HarmonicMap

/-- **(E.AP) and (E.D1)** for a harmonic link. With `φ = |V|`, `p` and `z_o` the even and odd parts
of `u`, `ℐ = angularDefect u x`, `ℱ = cubicTail u` and `d_1 = Π_1(V · p)`:
`t δ_φ ≥ ℐ + 18 ℱ + 8 ∫ φ² |p|² - 14 |∫ φ p|²`; with `Y = ‖z_o - v‖²`, `Y / t ≤ R₀ (1 - v_*) / 18`
and `‖V · p‖² ≤ Y / s`; and `‖d_1‖² / t ≤ .015 Z₀ R₀ v_* (1 - v_*)`. -/
theorem angular_energy_estimates {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (angularDefect u x + 18 * cubicTail u
        + 8 * (∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        - 14 * ‖∫ ξ, ‖normalizedHarmonic u ξ‖ • evenPart u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))‖ ^ 2
      ≤ (linkEnergy u - 6) * (sixHarmonics u x).deltaPhi) ∧
    ((∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        / (linkEnergy u - 6)
      ≤ (sixHarmonics u x).R₀ * (1 - (sixHarmonics u x).vStar) / 18) ∧
    (evenContractionMass u
      ≤ (∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        / firstHarmonicMass u) ∧
    (firstHarmonicMass (evenContraction u) / (linkEnergy u - 6)
      ≤ 0.015 * (sixHarmonics u x).Z₀ * (sixHarmonics u x).R₀ * (sixHarmonics u x).vStar
        * (1 - (sixHarmonics u x).vStar)) := by
  sorry

end HarmonicMap
