module

public import HarmonicMap.Defs.SixSphereComparison

/-!
# II.B.2: the stress identities and the third harmonic

`main.tex` lines 2998–3125: the scalar identities (E.S), (E.S1), the estimate (E.TC) for the third
harmonic, and their combination (E.B1). Used by II.3.4, II.5.2 and II.D.
-/

open Metric

@[expose] public section

namespace HarmonicMap

/-- **(E.B1)** for a harmonic link, with the last term of (E.TC) retained. The sums run over even
degrees `j = 2 i ≥ 0`, `x = w / z`, and `H_* = ⟨x_i x_j / ((x_i + 2 x_j) (x_j + 2 x_i))⟩`. II.3
drops the `H_*` term; II.5 and II.D use it. -/
theorem third_harmonic_inequality {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    -0.66 + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z) * (sixHarmonics u x).m
        + 0.02 * spread x * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
        - (0.10 + 0.13 * (x 0 - 1)) * (sixHarmonics u x).rOdd
        + 0.36 * (sixHarmonics u x).deltaPhi
        + (∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * (sixHarmonics u x).q (2 * i)
          + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
              - 2.1)
            * (sixHarmonics u x).M (2 * i)
          + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i)))
        + 0.308 * (sixHarmonics u x).m * (3 - 2 * spreadGain x) ^ 2 / 3
          * pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
      ≤ 0 := by
  sorry

end HarmonicMap
