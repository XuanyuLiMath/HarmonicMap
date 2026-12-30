module

public import HarmonicMap.SixSphere.CoreUses

/-!
# The integrated axis identity

III.1.12, `main.tex` lines 7314–7335. In the sum leading to (AX), the
energy of the product with an axis height contributes a constant 6/7.
The degree-one eigenvalue times the squared product norm cancels it.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The integral on the left of the rotation calculation for (AX), evaluated
by the stress identity in the direction of a unit vector `b`. -/
theorem self_axis_integral {k : ℕ} {u : 𝔼 6 → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼 6} (hb : ‖b‖ = 1) :
    let m := fun α (ξ : 𝔼 6) => (⟪ξ, b⟫ : ℝ) * u ξ α
    let D := fun α (ξ : 𝔼 6) => fderiv ℝ (homExt fun y => u y α) ξ b
    (∑ α, ((∫ ξ, gradNormSq (homExt (m α)) ξ ∂(sphereMeasure (𝔼 6)))
        - 6 * (∫ ξ, m α ξ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, D α ξ ^ 2 ∂(sphereMeasure (𝔼 6))))) =
      (linkEnergy u + 3 * (∫ ξ, ‖conformalField u b ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))) / 5 := by
  intro m D
  let μ := sphereMeasure (𝔼 6)
  let f := fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), b⟫ : ℝ) ^ 2
  let E := fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ
  have cf : Continuous f := (continuous_subtype_val.inner continuous_const).pow 2
  have ce : Continuous E :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val
      fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have sum_weight (w : sphere (0 : 𝔼 6) 1 → ℝ) (cw : Continuous w) :
      (∑ α, ∫ ξ, (u ξ α) ^ 2 * w ξ ∂μ) = ∫ ξ, w ξ ∂μ := by
    have iw (α : Fin (k + 1)) :
        Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (u ξ α) ^ 2 * w ξ) μ :=
      integrable_sphere_of_continuous 6 _
        ((((EuclideanSpace.proj α).continuous.comp cu).pow 2).mul cw)
    rw [← integral_finsetSum _ fun α _ => iw α]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq,
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow, one_mul]
  have hf : ∫ ξ, f ξ ∂μ = 1 / 7 := by
    have h := sphere_inner_moment 6 b b
    simp only [← pow_two, real_inner_self_eq_norm_sq, hb] at h
    exact h.trans (by norm_num)
  have hm : (∑ α, ∫ ξ, m α ξ ^ 2 ∂μ) = 1 / 7 := by
    simpa only [m, mul_pow, f, mul_comm (⟪_, b⟫ ^ 2)] using (sum_weight f cf).trans hf
  have hg (α : Fin (k + 1)) :
      (∫ ξ, gradNormSq (homExt (m α)) ξ ∂μ) =
        ∫ ξ, (u ξ α) ^ 2 * (E ξ * f ξ + (1 - f ξ)) ∂μ := by
    let c : 𝔼 k := EuclideanSpace.single α 1
    have hc (v : 𝔼 k) : ⟪v, c⟫ = v α := by simp [c, EuclideanSpace.inner_single_right]
    simpa only [m, E, f, hc, zero_add, hb, one_pow, mul_comm (⟪_, b⟫ ^ 2)] using
      (integral_gradNormSq_linear_mul_height hu hharm b 0 c).2
  have hgrad : (∑ α, ∫ ξ, gradNormSq (homExt (m α)) ξ ∂μ) =
      (∫ ξ, E ξ * f ξ ∂μ) + (1 - 1 / 7) := by
    have i₁ : Integrable (fun ξ => E ξ * f ξ) μ :=
      integrable_sphere_of_continuous 6 _ (ce.mul cf)
    have i₂ := integrable_sphere_of_continuous 6 _ cf
    have i₃ : Integrable (fun ξ => 1 - f ξ) μ := (integrable_const _).sub i₂
    rw [Finset.sum_congr rfl fun α _ => hg α,
      sum_weight (fun ξ => E ξ * f ξ + (1 - f ξ)) ((ce.mul cf).add (continuous_const.sub cf)),
      integral_add i₁ i₃, integral_sub (integrable_const _) i₂,
      hf, integral_const, probReal_univ, one_smul]
  have hD : (∑ α, ∫ ξ, D α ξ ^ 2 ∂μ) = ∫ ξ, ‖conformalField u b ξ‖ ^ 2 ∂μ := by
    have cD := continuous_sphere_restrict
      (contDiffOn_homExt_conformalField hu.contDiffOn b).continuousOn
    have hcoord (α : Fin (k + 1)) (ξ : sphere (0 : 𝔼 6) 1) :
        D α ξ = conformalField u b ξ α := by
      have h : HasFDerivAt (homExt fun y => u y α)
          ((EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ).comp (fderiv ℝ (homExt u) ξ)) ξ :=
        (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ).hasFDerivAt.comp (ξ : 𝔼 6)
          (hasFDerivAt_homExt_sphere hu.contDiffOn ξ.2)
      unfold D
      rw [h.fderiv]
      rfl
    have iD (α : Fin (k + 1)) :
        Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (conformalField u b ξ α) ^ 2) μ :=
      integrable_sphere_of_continuous 6 _ (((EuclideanSpace.proj α).continuous.comp cD).pow 2)
    simp_rw [hcoord]
    rw [← integral_finsetSum _ fun α _ => iD α]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      (EuclideanSpace.real_norm_sq_eq (conformalField u b ξ)).symm)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hgrad, hm, hD]
  have hs := conformalField_stress hu hharm b
  rw [hb, one_pow, one_mul] at hs
  norm_num at hs
  dsimp only [E, f, μ, linkEnergy]
  linarith only [hs]

end HarmonicMap
