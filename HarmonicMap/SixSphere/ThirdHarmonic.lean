module

public import HarmonicMap.SixSphere.ThirdHarmonicCore
public import HarmonicMap.SixSphere.CubicCoupling

/-!
# II.B.2: the stress identities and the third harmonic

`main.tex` lines 2998–3125: the scalar identities, the estimate (E.TC) for the third harmonic, and
their combination (E.B1). The sums run over even degrees `j = 2 i ≥ 0`, `x = w / z`, and
`H_* = ⟨x_i x_j / ((x_i + 2 x_j) (x_j + 2 x_i))⟩`. II.3 drops the `H_*` term; II.5 and II.D use it.
Consumed by II.3.4, II.5.2 and II.D.
-/

open Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}

/-- The third-harmonic estimate `(E.TC)` in raw form, before dividing by the excess energy. -/
private theorem cubic_tc_raw (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) :
    3.96 * weightedPair u 1 - 0.308 * (firstHarmonicMass u * spread x)
        * ((1 - spreadGain x) - (3 - 2 * spreadGain x) ^ 2 / 3
          * pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a))))
      ≤ 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) := by
  have hD6 := cubic_square_completion hu hF hs (fun _ _ => 1) (spreadGain x)
  rw [rowCost_one (frame_weights hF hs).1 (frame_weights hF hs).2.2,
    show (∑ i, ∑ j, (x i - x j) * (fun _ _ => (1 : ℝ)) i j * cubicEntry u e i j)
      = weightedPair u 1 from by
        rw [weightedPair_one hu hF hs]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring] at hD6
  nlinarith [hD6]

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
  have htpos : (0 : ℝ) < linkEnergy u - 6 := by linarith
  have htne : (linkEnergy u - 6) ≠ 0 := ne_of_gt htpos
  have hE1 := third_harmonic_core hu hharm hF hs ht
  have hD7 := cubic_tc_raw hu hF hs
  have hq3 : (sixHarmonics u x).q 3 = degreeMass u 3 / (linkEnergy u - 6) :=
    sixHarmonics_q (by norm_num)
  have hM3 : (sixHarmonics u x).M 3 = weightedMass u 3 / (linkEnergy u - 6) :=
    (sixHarmonics_MN (by norm_num)).1
  have hmv : (sixHarmonics u x).m = firstHarmonicMass u * spread x / (linkEnergy u - 6) := by
    change spread x / (sixHarmonics u x).z = _
    rw [show (sixHarmonics u x).z = (linkEnergy u - 6) / firstHarmonicMass u from rfl]
    field_simp
  -- divide `(E.TC)` by the excess energy `t`
  have hD7t : 3.96 * (weightedPair u 1 / (linkEnergy u - 6))
        - 0.308 * (sixHarmonics u x).m * ((1 - spreadGain x) - (3 - 2 * spreadGain x) ^ 2 / 3
          * pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a))))
      ≤ 11.7 * (6 / 13 * (sixHarmonics u x).q 3 - (sixHarmonics u x).M 3) := by
    rw [hq3, hM3, hmv,
      show (3.96 * (weightedPair u 1 / (linkEnergy u - 6))
          - 0.308 * (firstHarmonicMass u * spread x / (linkEnergy u - 6))
            * ((1 - spreadGain x) - (3 - 2 * spreadGain x) ^ 2 / 3
              * pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))))
        = (3.96 * weightedPair u 1 - 0.308 * (firstHarmonicMass u * spread x)
            * ((1 - spreadGain x) - (3 - 2 * spreadGain x) ^ 2 / 3
              * pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))))
          / (linkEnergy u - 6) from by field_simp,
      show (11.7 * (6 / 13 * (degreeMass u 3 / (linkEnergy u - 6))
            - weightedMass u 3 / (linkEnergy u - 6)))
        = (11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3)) / (linkEnergy u - 6) from by
          field_simp]
    exact (div_le_div_iff_of_pos_right htpos).mpr hD7
  nlinarith [hE1, hD7t]

end HarmonicMap
