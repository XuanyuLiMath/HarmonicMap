module

public import HarmonicMap.SixSphere.SelfSpectral

/-!
# Combining the two spectral identities with the diagonal comparison

III.1.7, (GC). The three series in the calculation below are the even
parts of the energy, first weighted identity and cubic identity.
-/

public section

namespace HarmonicMap

/-- Scalar collection step of (GC), before distributing the coefficients over
the even series. The variable `y` stands for `1 - 18 x` in the paper. -/
theorem self_gc_scalar {m k z d y A J P r X δ q u v w F₀ F₁ B T C β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hk : k = 1 + m + m * z / 18 - d / 18 * y - δ)
    (hq : 18 * q = 1 - r - u)
    (h₁ : m - 0.3 * k ≤ v + 5.4 * q + 0.4 * r - (0.44 * P - 0.308 * (1 - A) * m))
    (h₂ : 13 / 11 * m - 3 / 22 * k + w - 13 / 44 * (X - 1) * r ≤ P)
    (h₃ : 2 * P - J * m ≤ 18 * q)
    (hgd : F₀ - F₁ * m + B * y + T * δ + C ≤ 0) :
    let Q := 0.44 + 2 * γ
    let A₀ := 0.36 + 3 * γ / 11
    let H := β * B + A₀ * d / 18
    let G := A₀ + β * T
    β * F₀ + (0.852 + 0.308 * A - 0.02 * z - β * F₁ + γ * (23 / 11 - J - z / 66)) * m
      + H * y + (-0.10 + γ - 13 / 44 * Q * (X - 1)) * r + G * δ + β * C
      + ((0.3 + γ) * u - v + Q * w) ≤ 0.66 + 14 / 11 * γ := by
  dsimp only
  linear_combination h₁ + (0.44 + 2 * γ) * h₂ + γ * h₃ + β * hgd +
    (0.3 + γ) * hq + (0.36 + 3 * γ / 11) * hk

/-- The inverse-mass factor written as an exact difference at `x = 1/18`. -/
theorem self_kE_split (D : SixHarmonics) (hs : 0 < D.s) (ht : 0 < D.t) :
    D.kE = 1 + D.m + D.m * D.z / 18 - spread D.x / 18 * (1 - 18 * ((1 - D.s) / D.t))
      - D.deltaPhi := by
  unfold SixHarmonics.deltaPhi SixScalars.m SixScalars.z
  field_simp
  ring

/-- Combine the three summable even series term by term, with the signs of (GC). -/
theorem self_gc_even_sum (D : SixHarmonics)
    (hq : Summable fun j => (sphericalEigenvalue 6 j - 6) * D.q j)
    (hM : Summable D.M) (hL : Summable fun j => sphericalEigenvalue 6 j * D.M j)
    (hN : Summable D.N) (hC : Summable fun j => cDegree j * D.N j) (γ Q : ℝ) :
    (0.3 + γ) * (∑' i, (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i))
      - (∑' i, (0.4 * sphericalEigenvalue 6 (2 * i) + 2.1) * D.M (2 * i))
      + Q * (∑' i, (13 / 44 * ((sphericalEigenvalue 6 (2 * i) - 24) * D.M (2 * i))
          + 9 / 22 * ((cDegree (2 * i) - 22) * D.N (2 * i)))) =
    ∑' i, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
      + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
          - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
      + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)) := by
  have he : Function.Injective (fun i : ℕ => 2 * i) := fun _ _ h => by simpa using h
  have hv : Summable (fun j => (0.4 * sphericalEigenvalue 6 j + 2.1) * D.M j) :=
    ((hL.mul_left 0.4).add (hM.mul_left 2.1)).congr fun j => by ring
  have hw : Summable (fun j => 13 / 44 * ((sphericalEigenvalue 6 j - 24) * D.M j)
      + 9 / 22 * ((cDegree j - 22) * D.N j)) :=
    (((hL.sub (hM.mul_left 24)).mul_left (13 / 44)).add
      ((hC.sub (hN.mul_left 22)).mul_left (9 / 22))).congr fun j => by ring
  have hs := ((((hq.comp_injective he).hasSum.mul_left (0.3 + γ)).sub
    (hv.comp_injective he).hasSum).add ((hw.comp_injective he).hasSum.mul_left Q))
  exact (hs.congr_fun fun i => by simp only [Function.comp_apply]; ring).tsum_eq.symm

end HarmonicMap
