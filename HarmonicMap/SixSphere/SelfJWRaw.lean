module

public import HarmonicMap.SixSphere.OddReservePair
public import HarmonicMap.SixSphere.OddReserveSums
public import HarmonicMap.SixSphere.CubicCoupling
public import HarmonicMap.SixSphere.ThirdHarmonicScalar

/-!
# Cubic cancellation for diagonal adjustments

In `main.tex` III.1.11 (JW), each component of the adjustment can be chosen
independently. Apply the Part II projection with a pair-dependent divided difference.
The contribution vanishes on equal axes, even when the adjustment differs there.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

private theorem self_pair_termwise (β l X Y b f p q : ℝ) :
    pairTerm β ((q - p) * (X * Y) / (X - Y)) l X Y b f
      = 26.25 * β / 63 * (X * Y * ((-(X - Y) * f) * (p - q)
          - (-(X - Y) * f) ^ 2 / 2))
        + 0.792 / 63 * ((52.5 * β / 3.96 * Y * b * f)
          * (X * (X - Y) * ((1 - l) * X - Y) / (X + 2 * Y)))
        - 0.396 / 63 * ((52.5 * β / 3.96 * Y * b * f) ^ 2
          * (X * (X - Y) ^ 2 / (X + 2 * Y))) := by
  rw [pairTerm]
  by_cases he : X - Y = 0
  · simp [he]
  field_simp
  ring

/-- The odd exterior reserve dominates the pair sum after the cubic entries of the third
harmonic cancel (JW, `main.tex` III.1.11). -/
theorem self_odd_cubic_ge (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i) (h7 : ∑ i, x i = 7) (T : TestCoeffs)
    {β : ℝ} (hβ : 0 ≤ β)
    {f : Fin 7 → Fin 7 → ℝ} (hf : ∀ i j, f j i = f i j) :
    let τ := fun i j => (T.p j - T.p i) * (x i * x j) / (x i - x j)
    firstHarmonicMass u * (0.308 * (3 - 2 * spreadGain x) ^ 2 / 3
          * (spread x * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
        + ∑ i, ∑ j, pairTerm β (τ i j) (spreadGain x) (x i) (x j) (T.a + T.p j) (f i j))
      ≤ 26.25 * β * oddReserve u e T + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1 := by
  intro τ
  set γ : Fin 7 → Fin 7 → ℝ := fun i j => -(x i - x j) * f i j with hγ_def
  set φ : Fin 7 → Fin 7 → ℝ := fun i j => 52.5 * β / 3.96 * x j * (T.a + T.p j) * f i j with hφ_def
  -- antisymmetry of `γ`
  have hγ : ∀ i j, γ j i = -γ i j := by
    intro i j
    simp only [hγ_def]
    rw [hf j i]; ring
  -- the exterior estimate, scaled by `26.25 β`
  have hJ3 := oddReserve_ge_nonneg hu hF hs hx T hγ
  have hJ3' : 26.25 * β * (firstHarmonicMass u / 63 * ∑ i, ∑ j, x i * x j
        * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2)
      - 2 * ∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j)
      ≤ 26.25 * β * oddReserve u e T :=
    mul_le_mul_of_nonneg_left hJ3 (by positivity)
  -- the square completion of the third harmonic
  have hD6 := cubic_square_completion hu hF hs (fun i j => 1 - φ i j) (spreadGain x)
  -- the cubic entries cancel termwise
  have hcub0 : -(52.5 * β) * (∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j)
      + 3.96 * (∑ i, ∑ j, (x i - x j) * (1 - φ i j) * cubicEntry u e i j)
      - 3.96 * (∑ i, ∑ j, (x i - x j) * cubicEntry u e i j) = 0 := by
    have key : ∀ i j, -(52.5 * β) * (γ i j * (T.a + T.p j) * x j * cubicEntry u e i j)
        + 3.96 * ((x i - x j) * (1 - φ i j) * cubicEntry u e i j)
        - 3.96 * ((x i - x j) * cubicEntry u e i j) = 0 := by
      intro i j; simp only [hφ_def, hγ_def]; ring
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    linear_combination key i j
  -- `weightedPair u 1` is the plain cubic sum
  have hWP := weightedPair_one hu hF hs
  -- the pair sum equals the exterior quadratic sum plus the row-cost pieces
  have hSpair : ∑ i, ∑ j, pairTerm β (τ i j) (spreadGain x) (x i) (x j) (T.a + T.p j) (f i j)
      = 26.25 * β / 63 * (∑ i, ∑ j, x i * x j * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2))
        + 0.792 / 63 * (∑ i, ∑ j, φ i j
            * (x i * (x i - x j) * ((1 - spreadGain x) * x i - x j) / (x i + 2 * x j)))
        - 0.396 / 63 * (∑ i, ∑ j, φ i j ^ 2 * (x i * (x i - x j) ^ 2 / (x i + 2 * x j))) := by
    have key : ∀ i j, pairTerm β (τ i j) (spreadGain x) (x i) (x j) (T.a + T.p j) (f i j)
        = 26.25 * β / 63 * (x i * x j * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2))
          + 0.792 / 63 * (φ i j
            * (x i * (x i - x j) * ((1 - spreadGain x) * x i - x j) / (x i + 2 * x j)))
          - 0.396 / 63 * (φ i j ^ 2 * (x i * (x i - x j) ^ 2 / (x i + 2 * x j))) := by
      intro i j
      exact self_pair_termwise β _ _ _ _ _ _ _
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- the row cost in terms of the plain cost and the `φ` corrections
  rw [rowCost_one_sub, rowCost_one hx h7] at hD6
  -- assemble: the key equality, then the two inequalities
  have hkey : firstHarmonicMass u * (0.308 * (3 - 2 * spreadGain x) ^ 2 / 3
          * (spread x * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
        + ∑ i, ∑ j, pairTerm β (τ i j) (spreadGain x) (x i) (x j) (T.a + T.p j) (f i j))
      = 26.25 * β * (firstHarmonicMass u / 63 * ∑ i, ∑ j, x i * x j
            * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2)
          - 2 * ∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j)
        + (3.96 * ∑ i, ∑ j, (x i - x j) * (1 - φ i j) * cubicEntry u e i j
          - 0.396 / 63 * firstHarmonicMass u * (49 * spread x * ((1 - spreadGain x)
                - (3 - 2 * spreadGain x) ^ 2 / 3
                  * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)))
            - 2 * ∑ i, ∑ j, φ i j
                * (x i * (x i - x j) * ((1 - spreadGain x) * x i - x j) / (x i + 2 * x j))
            + ∑ i, ∑ j, φ i j ^ 2 * (x i * (x i - x j) ^ 2 / (x i + 2 * x j))))
        + 0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        - 3.96 * weightedPair u 1 := by
    linear_combination firstHarmonicMass u * hSpair - hcub0 + 3.96 * hWP
  linarith [hJ3', hD6, hkey]


end HarmonicMap
