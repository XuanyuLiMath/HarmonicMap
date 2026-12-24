module

public import HarmonicMap.SixSphere.LengthVarianceBound

/-!
# Interpolation in the radius

`main.tex` lines 3706–3726: the bound for `Var((φ - r)²)` at a radius between `17/20` and `1`
follows from the two end points.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- Convexity interpolation for the variance (`main.tex` lines 3706–3726). -/
theorem lengthVariance_le_interpolate (x : Fin 7 → ℝ) {r r0 r1 c0 c1 θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hr : r = (1 - θ) * r0 + θ * r1) :
    lengthVariance x r
      ≤ (1 - θ) * ∫ ξ, (firstLength x ξ ^ 2 - 2 * r0 * firstLength x ξ - c0) ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
        + θ * ∫ ξ, (firstLength x ξ ^ 2 - 2 * r1 * firstLength x ξ - c1) ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) := by
  set c' := r ^ 2 + (1 - θ) * c0 + θ * c1 with hc'
  have hfl : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 => firstLength x ↑ξ) := by
    have hsc : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
          ∑ i, x i * (↑ξ : EuclideanSpace ℝ (Fin 7)) i ^ 2) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul
        (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ).continuous.comp
          continuous_subtype_val).pow 2)
    exact Real.continuous_sqrt.comp hsc
  have iY2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      ((firstLength x ↑ξ - r) ^ 2) ^ 2) (sphereMeasure (EuclideanSpace ℝ (Fin 7))) :=
    integrable_sphere_of_continuous 6 _ (((hfl.sub continuous_const).pow 2).pow 2)
  have iY : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      (firstLength x ↑ξ - r) ^ 2) (sphereMeasure (EuclideanSpace ℝ (Fin 7))) :=
    integrable_sphere_of_continuous 6 _ ((hfl.sub continuous_const).pow 2)
  have iA2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      (firstLength x ↑ξ ^ 2 - 2 * r0 * firstLength x ↑ξ - c0) ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin 7))) :=
    integrable_sphere_of_continuous 6 _
      ((((hfl.pow 2).sub (continuous_const.mul hfl)).sub continuous_const).pow 2)
  have iB2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      (firstLength x ↑ξ ^ 2 - 2 * r1 * firstLength x ↑ξ - c1) ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin 7))) :=
    integrable_sphere_of_continuous 6 _
      ((((hfl.pow 2).sub (continuous_const.mul hfl)).sub continuous_const).pow 2)
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ((firstLength x ↑ξ - r) ^ 2) ^ 2
      ≤ (1 - θ) * (firstLength x ↑ξ ^ 2 - 2 * r0 * firstLength x ↑ξ - c0) ^ 2
          + θ * (firstLength x ↑ξ ^ 2 - 2 * r1 * firstLength x ↑ξ - c1) ^ 2
          + (2 * c' * (firstLength x ↑ξ - r) ^ 2 - c' ^ 2) := by
    intro ξ
    have hnn : 0 ≤ θ * (1 - θ) * ((firstLength x ↑ξ ^ 2 - 2 * r0 * firstLength x ↑ξ - c0)
        - (firstLength x ↑ξ ^ 2 - 2 * r1 * firstLength x ↑ξ - c1)) ^ 2 :=
      mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
    have hident : (1 - θ) * (firstLength x ↑ξ ^ 2 - 2 * r0 * firstLength x ↑ξ - c0) ^ 2
          + θ * (firstLength x ↑ξ ^ 2 - 2 * r1 * firstLength x ↑ξ - c1) ^ 2
          + (2 * c' * (firstLength x ↑ξ - r) ^ 2 - c' ^ 2) - ((firstLength x ↑ξ - r) ^ 2) ^ 2
        = θ * (1 - θ) * ((firstLength x ↑ξ ^ 2 - 2 * r0 * firstLength x ↑ξ - c0)
          - (firstLength x ↑ξ ^ 2 - 2 * r1 * firstLength x ↑ξ - c1)) ^ 2 := by
      rw [hc', hr]; ring
    linarith [hident, hnn]
  have hRHS : ∫ ξ, ((1 - θ) * (firstLength x ↑ξ ^ 2 - 2 * r0 * firstLength x ↑ξ - c0) ^ 2
        + θ * (firstLength x ↑ξ ^ 2 - 2 * r1 * firstLength x ↑ξ - c1) ^ 2
        + (2 * c' * (firstLength x ↑ξ - r) ^ 2 - c' ^ 2))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
      = (1 - θ) * (∫ ξ, (firstLength x ↑ξ ^ 2 - 2 * r0 * firstLength x ↑ξ - c0) ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        + θ * (∫ ξ, (firstLength x ↑ξ ^ 2 - 2 * r1 * firstLength x ↑ξ - c1) ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
        + (2 * c' * (∫ ξ, (firstLength x ↑ξ - r) ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))) - c' ^ 2) := by
    have iAB : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
        (1 - θ) * (firstLength x ↑ξ ^ 2 - 2 * r0 * firstLength x ↑ξ - c0) ^ 2
          + θ * (firstLength x ↑ξ ^ 2 - 2 * r1 * firstLength x ↑ξ - c1) ^ 2)
        (sphereMeasure (EuclideanSpace ℝ (Fin 7))) :=
      (iA2.const_mul (1 - θ)).add (iB2.const_mul θ)
    have iCD : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
        2 * c' * (firstLength x ↑ξ - r) ^ 2 - c' ^ 2)
        (sphereMeasure (EuclideanSpace ℝ (Fin 7))) :=
      (iY.const_mul (2 * c')).sub (integrable_const (c' ^ 2))
    rw [integral_add iAB iCD, integral_add (iA2.const_mul (1 - θ)) (iB2.const_mul θ),
      integral_sub (iY.const_mul (2 * c')) (integrable_const (c' ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      one_smul]
  have ilam : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      (1 - θ) * (firstLength x ↑ξ ^ 2 - 2 * r0 * firstLength x ↑ξ - c0) ^ 2
        + θ * (firstLength x ↑ξ ^ 2 - 2 * r1 * firstLength x ↑ξ - c1) ^ 2
        + (2 * c' * (firstLength x ↑ξ - r) ^ 2 - c' ^ 2))
      (sphereMeasure (EuclideanSpace ℝ (Fin 7))) :=
    ((iA2.const_mul (1 - θ)).add (iB2.const_mul θ)).add
      ((iY.const_mul (2 * c')).sub (integrable_const (c' ^ 2)))
  have hmono := integral_mono iY2 ilam hpt
  rw [hRHS] at hmono
  unfold lengthVariance
  nlinarith [hmono, sq_nonneg ((∫ ξ, (firstLength x ↑ξ - r) ^ 2
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))) - c')]

end HarmonicMap
