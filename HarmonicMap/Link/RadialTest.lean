module

public import HarmonicMap.Defs.RadialTest
public import HarmonicMap.Defs.TangentMap
public import HarmonicMap.Defs.Link
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Admissibility of the separated test field

For a degree-0 homogeneous `U` and a link variation `W` along `U`, the separated field
`sepTestField η W` is an admissible test field for the stability of `U` whenever `η` is smooth,
compactly supported and vanishes near `0`.
-/

open scoped ContDiff Topology

@[expose] public section

namespace HarmonicMap

/-- The separated test field is an admissible variation of a degree-0 homogeneous map. -/
theorem sepTestField_isAdmissibleVariation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U W : E → F} (hUhom : ∀ c : ℝ, 0 < c → ∀ x, U (c • x) = U x) (hW : IsLinkVariation U W)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) :
    IsAdmissibleVariation U (sepTestField η W) := by
  obtain ⟨hWsmooth, hWperp⟩ := hW
  obtain ⟨ε, hε, heqon⟩ := hη0
  have h0 : η 0 = 0 := by simpa using heqon (Set.mem_Iio.mpr hε)
  -- The field vanishes on `ball 0 ε`, hence eventually near `0`.
  have hev : sepTestField η W =ᶠ[𝓝 (0 : E)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with y hy
    have hyn : ‖y‖ < ε := by rwa [Metric.mem_ball, dist_zero_right] at hy
    have hz : η ‖y‖ = 0 := by simpa using heqon (Set.mem_Iio.mpr hyn)
    simp only [sepTestField, hz, zero_smul, Pi.zero_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Smoothness: smooth off `0` by homogeneity, and `≡ 0` near `0`.
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x 0 with hx | hx
    · subst hx
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hnorm : ContDiffAt ℝ ∞ (fun y : E => ‖y‖) x := contDiffAt_norm ℝ hx
      have heta : ContDiffAt ℝ ∞ (fun y : E => η ‖y‖) x := hη.comp_contDiffAt x hnorm
      have hhom : ContDiffAt ℝ ∞ (homExt W) x :=
        hWsmooth.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
      exact heta.smul hhom
  · -- Compact support: `η ∘ ‖·‖` is supported in a closed ball, compact in finite dimension.
    obtain ⟨R, hR⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (IsCompact.isBounded hηc)
    have hcs0 : HasCompactSupport (fun x : E => η ‖x‖) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) ?_
      intro x hx
      refine image_eq_zero_of_notMem_tsupport (f := η) (x := ‖x‖) ?_
      intro hmem
      refine hx ?_
      rw [mem_closedBall_zero_iff]
      have h1 := mem_closedBall_zero_iff.mp (hR hmem)
      rwa [Real.norm_of_nonneg (norm_nonneg x)] at h1
    exact HasCompactSupport.smul_right (f' := homExt W) hcs0
  · -- `0` is not in the support, since the field vanishes near `0`.
    exact notMem_tsupport_iff_eventuallyEq.mpr hev
  · -- Pointwise orthogonality to `U`.
    intro x
    rcases eq_or_ne x 0 with hx | hx
    · subst hx
      simp only [sepTestField, norm_zero, h0, zero_smul, inner_zero_right]
    · have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hξ : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right,
          norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hxnorm]
      have hUeq : U x = U (‖x‖⁻¹ • x) := by
        have hxx : ‖x‖ • (‖x‖⁻¹ • x) = x := by
          rw [smul_smul, mul_inv_cancel₀ hxnorm, one_smul]
        calc U x = U (‖x‖ • (‖x‖⁻¹ • x)) := by rw [hxx]
          _ = U (‖x‖⁻¹ • x) := hUhom ‖x‖ (norm_pos_iff.mpr hx) _
      have hperp : inner ℝ (U x) (homExt W x) = 0 := by
        have hz := hWperp (‖x‖⁻¹ • x) hξ
        rw [← hUeq] at hz
        exact hz
      simp only [sepTestField, real_inner_smul_right, hperp, mul_zero]

end HarmonicMap
