module

public import P2.CoreUses

/-!
# The diagonal square of the test with a correction (`main.tex` lines 2007–2075)

The specializations of the shared `CoreUses` bounds (`integral_currentPairing_corrMap_le`,
`diagSquare_le`) to the test `stressTest x` of II.5, together with the scalar step that turns the
diagonal square into the gain of the comparison. The scalar bounds on `s`, `t`, `B` and
`n₂ = degreeMass u 2` are the hypotheses from (E.1), (E.13) and the degree masses [II.B.45].
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The current of the diagonal correction for the stress test (`main.tex` line 2043). -/
theorem integral_currentPairing_stressTest_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (h0 : ∑ i, x i * (stressTest x).p i = 0) :
    ∫ ξ, currentPairing (d := 6) u (fun ζ => corrMap u e (stressTest x) ζ)
        (corrMap u e (stressTest x)) ξ ∂(sphereMeasure (𝔼 6))
      ≤ -(firstHarmonicMass u / 7) * ∑ i, (x i * (stressTest x).p i) ^ 2
        + 7 / 8 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2) * (stressTest x).correction x :=
  integral_currentPairing_corrMap_le hu hharm hF hs h0

/-- The diagonal square of the stress test is `≤ 12 T_p + 6.2 ∑ (x_i p_i)²` (`main.tex` line 2062).
The bounds on the scalars are those of (E.1), (E.13) and the degree masses. -/
theorem diagSquare_stressTest_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (h0 : ∑ i, x i * (stressTest x).p i = 0)
    (hxnn : ∀ i, 0 ≤ x i) (hsl : firstHarmonicMass u ≤ 1) (hs' : 0.9557 ≤ firstHarmonicMass u)
    (ht : linkEnergy u - 6 ≤ 0.32) (hB : ‖sphereAverage u‖ ^ 2 ≤ 0.0036)
    (hn2 : degreeMass u 2 ≤ 0.0443) :
    diagSquare u e x (stressTest x)
      ≤ 12 * (stressTest x).correction x + 6.2 * ∑ i, (x i * (stressTest x).p i) ^ 2 := by
  have hr : (1 : ℝ) ≤ (stressTest x).r := by norm_num [stressTest]
  have hk : (stressTest x).r - 1 ≤ 4.5 * (stressTest x).kZ := by norm_num [stressTest]
  have hcorr : 0 ≤ (stressTest x).correction x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hxnn i) (sq_nonneg _)
  have hQ : 0 ≤ ∑ i, (x i * (stressTest x).p i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine (diagSquare_le hu hharm hF hs hr hk h0).trans ?_
  have hkz : (stressTest x).kZ = 79 / 42 := rfl
  have hrr : (stressTest x).r = 7 := rfl
  rw [hkz, hrr]
  have hbig : (1 + 0.75 * 7) + ((7 : ℝ) - 1) * (1 - firstHarmonicMass u)
      + 2.25 * (79 / 42) ^ 2 * (1 / 7 + (linkEnergy u - 6) / 2
          + 20 / 7 * (4 * ‖sphereAverage u‖ ^ 2 + 16 / 9 * degreeMass u 2))
      + (4.5 * (79 / 42) - (7 - 1)) * (7 / 8 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2))
      ≤ 12 := by nlinarith [hs', ht, hB, hn2]
  have hsmall : firstHarmonicMass u / 7
      * (((7 : ℝ) - 1) + 11.25 * (79 / 42) ^ 2 - (4.5 * (79 / 42) - (7 - 1))) ≤ 6.2 := by
    nlinarith [hsl, hs.le]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hsmall hQ)
  exact (mul_le_mul_of_nonneg_left hbig hcorr).trans_eq (mul_comm _ _)

end HarmonicMap
