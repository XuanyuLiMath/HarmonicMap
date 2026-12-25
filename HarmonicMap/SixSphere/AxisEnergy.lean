module

public import HarmonicMap.SixSphere.CoreUses

/-!
# The axis energy for the diagonal test (`main.tex` lines 1508–1519)

The numerical specializations of the general bounds for the test of II.5: the linear
bound with `D_f = 70` and the energy of a conformal field along one axis. The bounds on the scalars
`t`, `B` and `n₂ = degreeMass u 2` are the hypotheses supplied by (E.1), (E.13) and the degree
masses.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- **(E.AX), the linear bound for the diagonal test**: `H^{[7]}(f P) ≤ 70 ‖f‖²` on linear `f`
(`main.tex` line 1514, with `D_f = 70` from line 1998). -/
theorem isLinearBound_seven (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hsx : firstHarmonicMass u * x 0 ≤ 1.95)
    (hB : ‖sphereAverage u‖ ^ 2 ≤ 0.0036) (hn2 : degreeMass u 2 ≤ 0.0443) :
    IsLinearBound u 7 70 := by
  refine isLinearBound_of_unit (c₀ := 3.15) (by norm_num) (fun b hb => ?_) (by norm_num)
  have hax := energy_linear_ge hu hharm hb
  have hAb : ‖firstHarmonic u b‖ ^ 2 ≤ 1.95 := by
    have h1 := normSq_normalizedHarmonic_le hF hs b
    rw [hb, one_pow, mul_one] at h1
    have hAV : ‖firstHarmonic u b‖ ^ 2 = firstHarmonicMass u * ‖normalizedHarmonic u b‖ ^ 2 := by
      rw [normalizedHarmonic, smul_apply, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow,
        sq_abs, Real.sq_sqrt hs.le, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [hAV]
    nlinarith [mul_le_mul_of_nonneg_left h1 hs.le, hsx]
  nlinarith [hax, hAb, hB, hn2]

/-- The energy of the conformal field along axis `e_i` is below `0.57 + (5/7) s x_i` (`main.tex`
line 2068). -/
theorem integral_normSq_conformalField_bound (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x) (i : Fin 7)
    (ht : linkEnergy u - 6 ≤ 0.32) (hB : ‖sphereAverage u‖ ^ 2 ≤ 0.0036)
    (hn2 : degreeMass u 2 ≤ 0.0443) :
    ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ 0.57 + 5 / 7 * (firstHarmonicMass u * x i) := by
  have h := integral_normSq_conformalField_le hu hharm hF i
  nlinarith [h, ht, hB, hn2]

end HarmonicMap
