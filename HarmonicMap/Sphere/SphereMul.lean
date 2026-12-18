module

public import HarmonicMap.Defs.HarmonicLadder
public import HarmonicMap.Analysis.L2Parseval
public import HarmonicMap.Sphere.Parseval
public import HarmonicMap.Sphere.Moments

/-!
# Multiplication by a coordinate on `L²(S^d)`

The operator `sphereMul d e` of `HarmonicMap.Defs.HarmonicLadder`: its values, symmetry, norm,
and its action on constants (`main.tex` lines 576–599).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace ENNReal

@[expose] public section

namespace HarmonicMap

/-- `sphereMul` multiplies by `⟨ξ, e⟩`. -/
theorem coeFn_sphereMul (d : ℕ) (e : EuclideanSpace ℝ (Fin (d + 1)))
    (φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ⇑(sphereMul d e φ) =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ * φ ξ := by
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    ((memLp_top_inner_sphere d e).toLp _) φ).trans ?_
  filter_upwards [(memLp_top_inner_sphere d e).coeFn_toLp] with ξ hξ
  simp only [ContinuousLinearMap.mul_apply']
  rw [hξ]

/-- `sphereMul` is symmetric. -/
theorem sphereMul_symm (d : ℕ) (e : EuclideanSpace ℝ (Fin (d + 1)))
    (φ ψ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ⟪sphereMul d e φ, ψ⟫ = ⟪φ, sphereMul d e ψ⟫ := by
  rw [inner_eq_integral_of_aeeq _ _ (coeFn_sphereMul d e φ) Filter.EventuallyEq.rfl,
    inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl (coeFn_sphereMul d e ψ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  ring

/-- `sphereMul` is a contraction for a unit vector. -/
theorem norm_sphereMul_le {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    (φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ‖sphereMul d e φ‖ ≤ ‖φ‖ := by
  have hg : ‖(memLp_top_inner_sphere d e).toLp
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫)‖ ≤ 1 := by
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [eLpNorm_exponent_top (memLp_top_inner_sphere d e).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun ξ => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.mp ξ.2, one_mul]
    exact he.le
  unfold sphereMul
  rw [ContinuousLinearMap.holderL_apply_apply]
  refine (ContinuousLinearMap.norm_holder_apply_apply_le _ _ _).trans ?_
  rw [ContinuousLinearMap.opNorm_mul, one_mul]
  calc ‖(memLp_top_inner_sphere d e).toLp _‖ * ‖φ‖
      ≤ 1 * ‖φ‖ := by gcongr
    _ = ‖φ‖ := one_mul _

/-- Degree zero of the ladder: `x · const` is a linear form and `(d + 1) ∫ x² = 1`. -/
theorem sphereMul_mem_of_zero {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hφ : φ ∈ sphericalHarmonic d 0) :
    sphereMul d e φ ∈ sphericalHarmonic d 1 ∧
      ((d : ℝ) + 1) * ‖sphereMul d e φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  -- Degree-`0` harmonics are the constants: `φ = c • 1`.
  rw [sphericalHarmonic_zero_eq d] at hφ
  set one : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (MeasureTheory.memLp_const (1 : ℝ)).toLp
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (1 : ℝ)) with hone_def
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hφ
  have hone : ⇑one =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))] fun _ => (1 : ℝ) := by
    rw [hone_def]; exact MeasureTheory.MemLp.coeFn_toLp _
  -- The a.e. value of `φ` is the constant `c`.
  have hφc : ⇑φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))] fun _ => c := by
    rw [← hc]
    filter_upwards [MeasureTheory.Lp.coeFn_smul c one, hone] with ξ h1 h2
    simp only [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]
  -- The a.e. value of `sphereMul d e φ` is the linear form `⟪ξ, e⟫ · c`.
  have hmul : ⇑(sphereMul d e φ) =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ * c := by
    filter_upwards [coeFn_sphereMul d e φ, hφc] with ξ h1 h2
    rw [h1, h2]
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  -- `∫ ⟨ξ, e⟩² = 1 / (d + 1)`.
  have hI : (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 1 / ((d : ℝ) + 1) := by
    rw [sphere_inner_moment d e e, real_inner_self_eq_norm_sq, he]; norm_num
  refine ⟨?_, ?_⟩
  · -- Membership in degree one, as the linear form of `c • e`.
    rw [sphericalHarmonic_one_eq d]
    refine Submodule.subset_span ⟨c • e, ?_⟩
    filter_upwards [hmul] with ξ h
    rw [h, real_inner_smul_right]; ring
  · -- The energy identity.
    have hnmul : ‖sphereMul d e φ‖ ^ 2 = c ^ 2 * (1 / ((d : ℝ) + 1)) := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hmul hmul, ← hI,
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      ring
    have hnphi : ‖φ‖ ^ 2 = c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hφc hφc]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    rw [hnmul, hnphi]
    field_simp

end HarmonicMap
