module

public import HarmonicMap.Defs.RadialTest
public import HarmonicMap.Defs.TangentMap
public import HarmonicMap.Defs.Link
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Calculus.GradInner
public import HarmonicMap.Port.Polar
public import HarmonicMap.Sphere.Polar
public import HarmonicMap.Sphere.Measure

/-!
# Separation of variables for the second variation

For the separated test field `Ψ(rξ) = η(r) W(ξ)` the second variation of a smooth degree-0
homogeneous map splits into a radial and an angular factor (`main.tex` `pr:link`, lines 263–266):
`Q_U(Ψ) = M ((∫ r^d η'²) ∫ |W|² + (∫ r^{d-2} η²) Q(W))`, with `M` the total mass of
`volume.toSphere` and the angular integrals taken for the normalized measure.
-/

open MeasureTheory
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- Pointwise gradient of the separated field: the cross term vanishes
(`main.tex` lines 264–269). -/
theorem gradNormSq_sepTestField_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (η : ℝ → ℝ) {W : E → F} (hη : ContDiff ℝ ∞ η)
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) :
    gradNormSq (sepTestField η W) x =
      deriv η ‖x‖ ^ 2 * ‖homExt W x‖ ^ 2 + η ‖x‖ ^ 2 * gradNormSq (homExt W) x := by
  sorry

/-- Integrability of the radial-energy term `η'(‖x‖)² ‖homExt W x‖²`. -/
theorem integrable_sepTestField_radialTerm {d k : ℕ}
    {W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) :
    Integrable (fun x => deriv η ‖x‖ ^ 2 * ‖homExt W x‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- Integrability of the angular (Jacobi) term
`η(‖x‖)² (|∇ homExt W|² - |∇ homExt U|² ‖homExt W‖²)`. -/
theorem integrable_sepTestField_angularTerm {d k : ℕ}
    {U W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hU : ContDiffOn ℝ ∞ (homExt U) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) :
    Integrable (fun x => η ‖x‖ ^ 2 *
        (gradNormSq (homExt W) x - gradNormSq (homExt U) x * ‖homExt W x‖ ^ 2))
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- Separation of variables for `Q_U` on the separated test field. -/
theorem secondVariation_sepTestField_eq {d k : ℕ}
    {U W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hU : IsSmoothTangentMap (d + 1) k U) (hW : IsLinkVariation U W) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) :
    secondVariation U (sepTestField η W) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.real Set.univ) *
        ((∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv η r ^ 2) *
            (∫ ξ, ‖W ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) +
          (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2) * shiftedJacobiForm 0 U W) := by
  sorry

end HarmonicMap
