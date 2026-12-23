module

public import HarmonicMap.SixSphere.Strain

/-!
# II.A.3: the matched projection estimates

`main.tex` lines 2831–2875 and II.1.2. **Shared with Part III:** `k ≥ 6` is allowed, and for `k = 6`
these are equations (14) and (15) of chapter 1 (lines 4585–4613).
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- **II.A.3.** For a stable link `u : S⁶ → S^k` with `k ≥ 6` and `E ≥ 6`:
the energy fraction of every target direction is less than `.394`; `l_1 < .2943 E` and
`l_1 + l_2 < .55 E`, stated for all unit vectors and orthonormal pairs of the source; and
`∫ (u · ū)² ≤ B (B + .055 E)`. Consumes `strain_inequality` through (E.A6). -/
theorem projection_bounds {k : ℕ} (hk : 6 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    (hE : 6 ≤ linkEnergy u) :
    (∀ b : EuclideanSpace ℝ (Fin (k + 1)), ‖b‖ = 1 →
      ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, b⟫ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
        < 0.394 * linkEnergy u) ∧
    (∀ e : EuclideanSpace ℝ (Fin 7), ‖e‖ = 1 →
      ‖firstHarmonic u e‖ ^ 2 < 0.2943 * linkEnergy u) ∧
    (∀ e e' : EuclideanSpace ℝ (Fin 7), ‖e‖ = 1 → ‖e'‖ = 1 → ⟪e, e'⟫ = 0 →
      ‖firstHarmonic u e‖ ^ 2 + ‖firstHarmonic u e'‖ ^ 2 < 0.55 * linkEnergy u) ∧
    ∫ ξ, ⟪u ξ, sphereAverage u⟫ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
      ≤ ‖sphereAverage u‖ ^ 2 * (‖sphereAverage u‖ ^ 2 + 0.055 * linkEnergy u) := by
  sorry

end HarmonicMap
