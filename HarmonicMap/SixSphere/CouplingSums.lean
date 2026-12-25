module

public import HarmonicMap.SixSphere.CouplingResidual
public import HarmonicMap.SixSphere.EvenOddPart

/-!
# The masses of `z_o - v` and `p - ū`

`main.tex` lines 3307–3331: the masses of the coordinates add up to `∫ |z_o - v|²` and to
`∫ |p - ū|² = ∫ |p|² - |ū|²`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- The degree-three odd tail sums over the coordinates to `∫ |z_o - v|²`. -/
theorem sum_integral_normSq_oddResidual (hu : IsSmoothLink 6 k u) :
    (∑ α, ∫ ξ, ‖oddPart u ξ α - firstHarmonic u ξ α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have hint : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖oddPart u (ξ : 𝔼 6) α - firstHarmonic u (ξ : 𝔼 6) α‖ ^ 2) (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _
      ((((EuclideanSpace.proj α).continuous.comp (continuous_sphere_oddPart hu)).sub
        ((EuclideanSpace.proj α).continuous.comp
          ((firstHarmonic u).continuous.comp continuous_subtype_val))).norm.pow 2)
  rw [← integral_finsetSum _ (fun α _ => hint α)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [EuclideanSpace.norm_sq_eq (oddPart u (ξ : 𝔼 6) - firstHarmonic u (ξ : 𝔼 6)),
    PiLp.sub_apply]

/-- The integral of the squared even residual is a variance: `∫ |p - ū|² = ∫ |p|² - B`. -/
theorem integral_normSq_evenResidual (hu : IsSmoothLink 6 k u) :
    (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) - ‖sphereAverage u‖ ^ 2 := by
  have hpc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) :=
    continuous_sphere_evenPart hu
  have hzc : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) :=
    continuous_sphere_oddPart hu
  have hz0 : ∫ ξ, oddPart u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) = 0 :=
    sphere_integral_eq_zero_of_odd' (f := oddPart u)
      (fun ξ => by simp only [oddPart, neg_neg]; module)
  have hsa : sphereAverage u = ∫ ξ, evenPart u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)) := by
    rw [sphereAverage, show (∫ ξ, u (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, (evenPart u (ξ : 𝔼 6) + oddPart u (ξ : 𝔼 6)) ∂(sphereMeasure (𝔼 6)) from
      integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
        (evenPart_add_oddPart (ξ : 𝔼 6)).symm),
      integral_add (integrable_sphere_of_continuous 6 _ hpc)
        (integrable_sphere_of_continuous 6 _ hzc), hz0, add_zero]
  have ipv : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ hpc
  have ipp : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖evenPart u (ξ : 𝔼 6)‖ ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (hpc.norm.pow 2)
  have ipc : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪sphereAverage u, evenPart u (ξ : 𝔼 6)⟫ : ℝ)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.inner hpc)
  have iAB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - 2 * ⟪sphereAverage u, evenPart u (ξ : 𝔼 6)⟫)
      (sphereMeasure (𝔼 6)) := ipp.sub (ipc.const_mul 2)
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖evenPart u (ξ : 𝔼 6) - sphereAverage u‖ ^ 2
      = (‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - 2 * ⟪sphereAverage u, evenPart u (ξ : 𝔼 6)⟫)
        + ‖sphereAverage u‖ ^ 2 := fun ξ => by
    rw [norm_sub_sq_real, real_inner_comm (evenPart u (ξ : 𝔼 6)) (sphereAverage u)]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add iAB (integrable_const (‖sphereAverage u‖ ^ 2)),
    integral_sub ipp (ipc.const_mul 2), integral_const_mul,
    integral_inner ipv (sphereAverage u), ← hsa, real_inner_self_eq_norm_sq, integral_const,
    probReal_univ, one_smul]
  ring

/-- The degree-two even tail sums over the coordinates to `∫ |p|² - B`. -/
theorem sum_integral_normSq_evenResidual (hu : IsSmoothLink 6 k u) :
    (∑ α, ∫ ξ, ‖evenPart u ξ α - sphereAverage u α‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) - ‖sphereAverage u‖ ^ 2 := by
  have hint : ∀ α, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖evenPart u (ξ : 𝔼 6) α - sphereAverage u α‖ ^ 2) (sphereMeasure (𝔼 6)) := fun α =>
    integrable_sphere_of_continuous 6 _
      ((((EuclideanSpace.proj α).continuous.comp (continuous_sphere_evenPart hu)).sub
        continuous_const).norm.pow 2)
  rw [← integral_normSq_evenResidual hu, ← integral_finsetSum _ (fun α _ => hint α)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [EuclideanSpace.norm_sq_eq (evenPart u (ξ : 𝔼 6) - sphereAverage u), PiLp.sub_apply]

end HarmonicMap
