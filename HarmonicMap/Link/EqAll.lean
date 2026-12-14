module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.Defs.LinkTestField
public import HarmonicMap.Link.JacobiForm
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Calculus.HomExt

/-!
# The stability upper bound from `eq:all`

`main.tex` `lem:pairs` (lines 361–402) and `pr:low` (line 409). For a smooth harmonic link
`u : S^d → S^k` and an orthonormal target basis `(b_α)`, the fields `W_{b_α} = P b_α - K_{b_α} u`
satisfy `eq:all`: `∑_α H_h(W_{b_α}) = k h c - (k - 2) E - h (k - 1) (B - ∫ ⟪ū, u⟫²)` with
`c = 1 - ‖ū‖²`, `B = ‖ū‖²` (the paper's `B (1 - ν) = B - ∫ (ū·u)²`); the identity holds for every
shift `h`. For `d = k = 3` (`h = 1`), stability gives `E ≤ 3 c`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

/-- The paired fields `W_b` are admissible link variations. -/
theorem linkTestField_isLinkVariation {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    IsLinkVariation u (linkTestField u b) := by
  sorry

/-- Rellich identity for `y = ⟪b, u⟫`: `∫ |∇y|² = ∫ |∇u|² y²` for a smooth harmonic link. -/
theorem rellich_inner_link {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ξ
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- The tangential projection `Pb = b - ⟪u, b⟫ u` has a smooth degree-0 extension. -/
theorem contDiffOn_homExt_proj {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ContDiffOn ℝ ∞ (homExt (fun ζ => b - ⟪u ζ, b⟫ • u ζ))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- On `S^d`, `|∇(Pb)|² = |∇⟪b, u⟫|² + ⟪b, u⟫² |∇u|²` (the cross term vanishes as `‖u‖ = 1`). -/
theorem gradNormSq_homExt_proj {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (b : EuclideanSpace ℝ (Fin (k + 1)))
    {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gradNormSq (homExt (fun ζ => b - ⟪u ζ, b⟫ • u ζ)) ξ
      = gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ξ
        + ⟪b, u ξ⟫ ^ 2 * gradNormSq (homExt u) ξ := by
  sorry

/-- For a unit `b`, `‖b - ⟪u, b⟫ u‖² = 1 - ⟪b, u⟫²` on `S^d`. -/
theorem normSq_proj_unit {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) {b : EuclideanSpace ℝ (Fin (k + 1))} (hb : ‖b‖ = 1)
    {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ‖b - ⟪u ξ, b⟫ • u ξ‖ ^ 2 = 1 - ⟪b, u ξ⟫ ^ 2 := by
  sorry

/-- For a unit target vector `b` and a harmonic link, `Q(W_b) = 3 ∫ |∇u|² ⟪b, u⟫² - E`
(`main.tex` lines 380–385). -/
theorem shiftedJacobiForm_zero_linkTestField_unit {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {b : EuclideanSpace ℝ (Fin (k + 1))} (hb : ‖b‖ = 1) :
    shiftedJacobiForm 0 u (linkTestField u b)
      = 3 * (∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ∫ ξ, gradNormSq (homExt u) ξ
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- Over an orthonormal target basis, `∑_α ∫ |∇u|² ⟪b_α, u⟫² = E` (Parseval, `‖u‖ = 1`). -/
theorem sum_integral_gradNormSq_mul_inner_sq_orthonormalBasis {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ α, (∫ ξ, gradNormSq (homExt u) ξ * ⟪b α, u ξ⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ ξ, gradNormSq (homExt u) ξ
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- The Jacobi-form part of `eq:all`: `∑_α Q(W_{b_α}) = -(k - 2) E` for a harmonic link. -/
theorem shiftedJacobiForm_zero_sum_orthonormalBasis {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ α, shiftedJacobiForm 0 u (linkTestField u (b α))
      = -((k : ℝ) - 2)
          * ∫ ξ, gradNormSq (homExt u) ξ
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- Pointwise Parseval identity for the paired fields: for an orthonormal basis `b` of `F`, a unit
vector `y` and any `m`, `∑_α ‖(b_α - ⟪y,b_α⟫ y) - (⟪m,y⟫ b_α - ⟪b_α,y⟫ m)‖²
= (N - 1) - 2(N - 1)⟪m,y⟫ + ‖m‖² + (N - 2)⟪m,y⟫²` with `N = dim F`. -/
theorem sum_normSq_linkTestField_pointwise {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F)
    {y : F} (hy : ‖y‖ = 1) (m : F) :
    ∑ α, ‖(b α - ⟪y, b α⟫ • y) - (⟪m, y⟫ • b α - ⟪b α, y⟫ • m)‖ ^ 2
      = ((Fintype.card ι : ℝ) - 1) - 2 * ((Fintype.card ι : ℝ) - 1) * ⟪m, y⟫
        + ‖m‖ ^ 2 + ((Fintype.card ι : ℝ) - 2) * ⟪m, y⟫ ^ 2 := by
  sorry

/-- `∫ ⟪ū, u⟫ = ‖ū‖²` for the normalized sphere measure. -/
theorem integral_inner_sphereAverage {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : ContinuousOn (homExt u) {0}ᶜ) :
    ∫ ξ, ⟪sphereAverage u, u ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ‖sphereAverage u‖ ^ 2 := by
  sorry

/-- The `L²` part of `eq:all`: `∑_α ∫ ‖W_{b_α}‖² = k (1 - B) - (k - 1)(B - ∫ ⟪ū, u⟫²)`. -/
theorem sum_integral_normSq_linkTestField_orthonormalBasis {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ α, ∫ ξ, ‖linkTestField u (b α) ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (k : ℝ) * (1 - ‖sphereAverage u‖ ^ 2)
        - ((k : ℝ) - 1)
            * (‖sphereAverage u‖ ^ 2
               - ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2
                   ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  sorry

/-- `eq:all` (general `d`, `k`, shift `h`): the sum of the shifted Jacobi forms of the paired
fields over an orthonormal target basis. -/
theorem shiftedJacobiForm_sum_orthonormalBasis {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ α, shiftedJacobiForm h u (linkTestField u (b α))
      = (k : ℝ) * h * (1 - ‖sphereAverage u‖ ^ 2)
        - ((k : ℝ) - 2)
            * (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - h * ((k : ℝ) - 1)
            * (‖sphereAverage u‖ ^ 2
               - ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2
                   ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  sorry

/-- Cauchy–Schwarz: `∫ ⟪ū, u⟫² ≤ ‖ū‖²` for a sphere-valued link. -/
theorem sphere_integral_inner_average_sq_le {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) :
    ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ ‖sphereAverage u‖ ^ 2 := by
  sorry

/-- `eq:all` for `d = k = 3`: `E ≤ 3 (1 - ‖ū‖²)`. -/
theorem energy_le_three_c_d3 (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hu : IsStableLink 3 3 u) :
    ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 4)))
      ≤ 3 * (1 - ‖sphereAverage u‖ ^ 2) := by
  sorry

end HarmonicMap
