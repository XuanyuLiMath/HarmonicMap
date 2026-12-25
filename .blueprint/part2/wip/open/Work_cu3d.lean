module

public import P2.Work_cu3c

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- `∫ ⟨u, V e_i⟩² ≤ s x_i²/7 + x_i (1 - s)`: the component of `u` on axis `e_i` carries at most its
share of the first harmonic and of the length defect (inner step of (E.A5)). -/
theorem integral_component_normalized_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (i : Fin 7) :
    ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ firstHarmonicMass u * x i ^ 2 / 7 + x i * (1 - firstHarmonicMass u) := by
  obtain ⟨hVij, hxnn, -⟩ := normalized_frame hF hs
  set w := normalizedHarmonic u (e i) with hw
  have hVn : ‖w‖ ^ 2 = x i := by
    rw [hw, ← real_inner_self_eq_norm_sq, hVij i i]; simp
  have clr : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => linkResidual u (ξ : 𝔼 6) := by
    simp only [linkResidual]
    exact ((continuous_sphere_restrict hu.contDiffOn.continuousOn).sub continuous_const).sub
      ((firstHarmonic u).continuous.comp continuous_subtype_val)
  have hres2 : residualMass u w
      ≤ ‖w‖ ^ 2 * ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [residualMass, ← integral_const_mul]
    refine integral_mono
      (integrable_sphere_of_continuous 6 _ ((continuous_const.inner clr).pow 2))
      (integrable_sphere_of_continuous 6 _ (continuous_const.mul (clr.norm.pow 2)))
      (fun ξ => ?_)
    have h2 : ⟪w, linkResidual u (ξ : 𝔼 6)⟫ ^ 2 ≤ (‖w‖ * ‖linkResidual u (ξ : 𝔼 6)‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w _) 2
    nlinarith [h2]
  have hBR : ‖sphereAverage u‖ ^ 2 + ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = 1 - firstHarmonicMass u := by
    have h := sphere_pythagoras 6 u hu.contDiffOn
    have h4 : ∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
      have h5 : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u ξ‖ ^ 2 = 1 := fun ξ => by
        rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow]
      simp only [h5]; simp
    have h7 : (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = firstHarmonicMass u := rfl
    have h8 : (∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := rfl
    rw [h4, h7, h8] at h
    linarith [h]
  have hcs2 : ⟪sphereAverage u, w⟫ ^ 2 ≤ ‖sphereAverage u‖ ^ 2 * x i := by
    have h2 : ⟪sphereAverage u, w⟫ ^ 2 ≤ (‖sphereAverage u‖ * ‖w‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ w) 2
    nlinarith [h2, hVn]
  rw [hVn] at hres2
  have hBRx : x i * ‖sphereAverage u‖ ^ 2 + x i * ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = x i * (1 - firstHarmonicMass u) := by rw [← mul_add, hBR]
  obtain ⟨heq, -⟩ := integral_component_eq hu hharm w
  rw [heq, normSq_adjoint_normalizedHarmonic hF hs i,
    show (((6 : ℕ) : ℝ) + 1) = 7 from by norm_num]
  nlinarith [hcs2, hres2, hBRx]

/-- **Bounds of the diagonal square** (`main.tex` lines 2007–2075, 3728–3830). The part of the trace
quadratic in the diagonal correction is bounded by the correction mass and the squares `(x_i p_i)²`,
for any test with `∑ x_i p_i = 0`. -/
theorem diagSquare_le (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {T : TestCoeffs} (hr : 1 ≤ T.r) (hk : T.r - 1 ≤ 4.5 * T.kZ)
    (h0 : ∑ i, x i * T.p i = 0) :
    diagSquare u e x T
      ≤ T.correction x * ((1 + 0.75 * T.r) + (T.r - 1) * (1 - firstHarmonicMass u)
          + 2.25 * T.kZ ^ 2 * (1 / 7 + (linkEnergy u - 6) / 2
              + 20 / 7 * (4 * ‖sphereAverage u‖ ^ 2 + 16 / 9 * degreeMass u 2))
          + (4.5 * T.kZ - (T.r - 1)) * (7 / 8 * (linkEnergy u - 6 + 6 * ‖sphereAverage u‖ ^ 2)))
        + firstHarmonicMass u / 7 * ((T.r - 1) + 11.25 * T.kZ ^ 2 - (4.5 * T.kZ - (T.r - 1)))
          * ∑ i, (x i * T.p i) ^ 2 := by
  obtain ⟨hVij, hxnn, -⟩ := normalized_frame hF hs
  have hS1 : (∑ i, T.p i ^ 2 * ∫ ξ, ⟪u ξ, normalizedHarmonic u (e i)⟫ ^ 2
          ∂(sphereMeasure (𝔼 6)))
      ≤ firstHarmonicMass u / 7 * ∑ i, (x i * T.p i) ^ 2
        + (1 - firstHarmonicMass u) * T.correction x := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (integral_component_normalized_le hu hharm hF hs i) (sq_nonneg (T.p i))).trans (le_of_eq ?_)
    rw [TestCoeffs.correction, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS2 : (∑ i, x i * T.p i ^ 2 * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ (1 / 7 + (linkEnergy u - 6) / 2
            + 20 / 7 * (4 * ‖sphereAverage u‖ ^ 2 + 16 / 9 * degreeMass u 2)) * T.correction x
        + 5 * firstHarmonicMass u / 7 * ∑ i, (x i * T.p i) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (integral_normSq_conformalField_le hu hharm hF i)
      (mul_nonneg (hxnn i) (sq_nonneg (T.p i)))).trans (le_of_eq ?_)
    rw [TestCoeffs.correction, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS3 := integral_currentPairing_corrMap_le hu hharm hF hs h0
  have hr1 : (0 : ℝ) ≤ T.r - 1 := by linarith
  have hkz : (0 : ℝ) ≤ 2.25 * T.kZ ^ 2 := by positivity
  have hk' : (0 : ℝ) ≤ 4.5 * T.kZ - (T.r - 1) := by linarith
  rw [diagSquare]
  refine (add_le_add (add_le_add (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left hS1 hr1)) (mul_le_mul_of_nonneg_left hS2 hkz))
      (mul_le_mul_of_nonneg_left hS3 hk')).trans (le_of_eq ?_)
  ring

end HarmonicMap
