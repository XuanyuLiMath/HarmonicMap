module

public import HarmonicMap.Defs.ComparisonCore
public import HarmonicMap.SixSphere.TestWedge
public import HarmonicMap.SixSphere.TestCross

/-!
# The odd exterior reserve without a diagonal correction

For the uncorrected test of III.1.11 (JW0), the odd reserve is a multiple of the difference
between the full and even exterior masses.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- Exact odd reserve when all diagonal corrections vanish. -/
theorem self_odd_reserve_eq {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hs : 0 < firstHarmonicMass u) (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
    (T : TestCoeffs) (hp : ∀ i, T.p i = 0) :
    oddReserve u e T = T.a ^ 2 * (wedgeMass u - evenWedgeMass u) / firstHarmonicMass u := by
  have hrot (v : 𝔼 6) : rotMap u e T v = T.a • normalizedHarmonic u v := by
    simp only [rotMap, ContinuousLinearMap.comp_apply, hp, add_zero, sourceDiag_const, map_smul]
  have hfull : ∫ ξ, (‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
        - ⟪u ξ, normalizedHarmonic u (ξ : 𝔼 6)⟫ ^ 2) ∂(sphereMeasure (𝔼 6))
      = wedgeMass u / firstHarmonicMass u := by
    refine Eq.trans ?_ (integral_normalized_wedge (w := u) hs)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have h : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
    simp only [h, one_pow, mul_one, real_inner_comm (u ξ)]
  rw [oddReserve, mul_div_assoc, sub_div, ← hfull, integral_wedge_parity hu,
    integral_normalized_wedge (w := evenPart u) hs, evenWedgeMass, add_sub_cancel_left,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [hrot, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
  ring

end HarmonicMap
