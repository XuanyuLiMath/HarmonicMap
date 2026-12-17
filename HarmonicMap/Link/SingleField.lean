module

public import HarmonicMap.Link.EqAll

/-!
# The single-field bound `eq:single`

`main.tex` `lem:pairs`, lines 371–372 and 381–386, for every `d`, `k` and every shift `h ≥ 0`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `|K_b x|² ≤ (|m|² - ⟨b, m⟩²) |x|²` for `K_b = b mᵗ - m bᵗ` and a unit vector `b`
(`main.tex` lines 384–385, the operator norm). -/
theorem normSq_rotation_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b : F}
    (hb : ‖b‖ = 1) (m x : F) :
    ‖⟪m, x⟫ • b - ⟪b, x⟫ • m‖ ^ 2 ≤ (‖m‖ ^ 2 - ⟪b, m⟫ ^ 2) * ‖x‖ ^ 2 := by
  sorry

/-- The `L²` norm of the field `W_b` (`main.tex` lines 384–386):
`∫ |W_b|² ≤ c - ∫ (b · (u - ū))²` for a unit vector `b`, `c = 1 - |ū|²`. -/
theorem integral_normSq_linkTestField_le {d k : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : IsSmoothLink d k u) {b : EuclideanSpace ℝ (Fin (k + 1))} (hb : ‖b‖ = 1) :
    ∫ ξ, ‖linkTestField u b ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ 1 - ‖sphereAverage u‖ ^ 2
        - ∫ ξ, ⟪b, u ξ - sphereAverage u⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- **`eq:single`** (`main.tex` lines 371–372): for a unit target vector `b` and `h ≥ 0`,
`H(W_b) ≤ 3 ∫ |∇u|² (b · u)² - E + h (c - ∫ (b · (u - ū))²)`. -/
theorem shiftedJacobiForm_linkTestField_le {d k : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {h : ℝ}
    (hh : 0 ≤ h) {b : EuclideanSpace ℝ (Fin (k + 1))} (hb : ‖b‖ = 1) :
    shiftedJacobiForm h u (linkTestField u b)
      ≤ 3 * (∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + h * (1 - ‖sphereAverage u‖ ^ 2
          - ∫ ξ, ⟪b, u ξ - sphereAverage u⟫ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  rw [shiftedJacobiForm_hShift_eq h hu.contDiffOn (linkTestField_isLinkVariation u hu b).1,
    shiftedJacobiForm_zero_linkTestField_unit u hu hharm hb]
  linarith [mul_le_mul_of_nonneg_left (integral_normSq_linkTestField_le hu hb) hh]

end HarmonicMap
