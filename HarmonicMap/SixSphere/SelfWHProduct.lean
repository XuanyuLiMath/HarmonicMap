module

public import HarmonicMap.SixSphere.SelfAxisUpper
public import HarmonicMap.SixSphere.DegreeSums
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Spectral sums of the height product

III.4A.4, `main.tex` lines 13839–13848. Use the two
weighted identities from the proof of (AX) without discarding
the higher modes.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 → 𝔽 k}

/-- The squared mass, round energy and constant projection of the product. -/
theorem self_wh_product (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {b : 𝔼} (hb : ‖b‖ = 1) :
    let g := fun ξ : 𝔼 => (⟪ξ, b⟫ : ℝ) • u ξ
    HasSum (degreeMass g) (1 / 7) ∧
    HasSum (fun j => sphericalEigenvalue 6 j * degreeMass g j)
      ((∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), b⟫ ^ 2 ∂(sphereMeasure 𝔼)) + (1 - 1 / 7)) ∧
    degreeMass g 0 = ‖firstHarmonic u b‖ ^ 2 / 49 := by
  intro g
  let m := fun α (ξ : 𝔼) => (⟪ξ, b⟫ : ℝ) * u ξ α
  let μ := sphereMeasure 𝔼
  let f := fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), b⟫ : ℝ) ^ 2
  let E := fun ξ : sphere (0 : 𝔼) 1 => gradNormSq (homExt u) ξ
  have cf : Continuous f := (continuous_subtype_val.inner continuous_const).pow 2
  have ce : Continuous E :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val
      fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have sum_weight (w : sphere (0 : 𝔼) 1 → ℝ) (cw : Continuous w) :
      (∑ α, ∫ ξ, (u ξ α) ^ 2 * w ξ ∂μ) = ∫ ξ, w ξ ∂μ := by
    have iw (α : Fin (k + 1)) :
        Integrable (fun ξ : sphere (0 : 𝔼) 1 => (u ξ α) ^ 2 * w ξ) μ :=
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
    let c : 𝔽 k := EuclideanSpace.single α 1
    have hc (v : 𝔽 k) : ⟪v, c⟫ = v α := by simp [c, EuclideanSpace.inner_single_right]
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
  have hsm (i : Fin (k + 1)) : ContDiffOn ℝ ∞ (homExt (m i)) {0}ᶜ :=
    (contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn).mul
      (contDiffOn_homExt_coord hu i)
  refine ⟨?_, ?_, ?_⟩
  · have h := hasSum_sum (s := Finset.univ) fun i _ => sphere_l2_parseval 6 (m i) (hsm i)
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [hm] at h
    exact h
  · have h := hasSum_sum (s := Finset.univ) fun i _ =>
      sphere_dirichlet_parseval 6 (m i) (hsm i)
    simp only [← Finset.mul_sum] at h
    rw [hgrad] at h
    exact h
  · rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div, degreeMass]
    refine Finset.sum_congr rfl fun i _ => ?_
    change harmonicComponentSq 6 0 (m i) = _
    have h := sphere_integral_inner_mul_inner hu.contDiffOn b (EuclideanSpace.single i 1)
    have hc (v : 𝔽 k) : ⟪v, EuclideanSpace.single i 1⟫ = v i := by
      simp [EuclideanSpace.inner_single_right]
    simp only [hc] at h
    rw [harmonicComponentSq_zero (hsm i)]
    unfold m
    rw [h]
    push_cast
    ring

end HarmonicMap
