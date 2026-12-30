module

public import HarmonicMap.SixSphere.TestGain
import HarmonicMap.Link.Residual
import Mathlib.Tactic.NormNum

/-!
# The weak component in the trace comparison

III.4A.5, `main.tex` line 13976. The degree-one contribution to the
weak mass is fixed by the matched frame. The remaining contribution
is bounded by the full residual mass.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weak coordinate has squared mass at most n + l/7 in (GP2). -/
theorem self_gp_weak {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    (∫ ξ, ⟪u ξ, f (Fin.last 6)⟫ ^ 2 ∂μ) ≤
      (1 - firstHarmonicMass u) + α (Fin.last 6) ^ 2 / 7 := by
  let i := Fin.last 6
  have ha : (firstHarmonic u).adjoint (f i) = α i • e i := by
    refine InnerProductSpace.ext_inner_left_basis e.toBasis fun j => ?_
    rw [e.coe_toBasis, ContinuousLinearMap.adjoint_inner_right, hA, real_inner_smul_left,
      real_inner_smul_right, f.inner_eq_ite, e.inner_eq_ite]
    by_cases h : j = i
    · subst j
      rfl
    · simp [h]
  have h₁ : (∫ ξ : 𝕊, ⟪firstHarmonic u (ξ : 𝔼), f i⟫ ^ 2 ∂μ) = α i ^ 2 / 7 := by
    have h := integral_inner_CLM_sq (firstHarmonic u) (f i)
    rw [ha, norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs] at h
    norm_num at h
    simpa only [real_inner_comm (f i)] using h
  rw [(integral_sq_inner_split hu (f i)).1, h₁, add_comm, ← integral_normSq_residual hu]
  refine add_le_add ?_ le_rfl
  let r := fun ξ : 𝕊 => u ξ - firstHarmonic u (ξ : 𝔼)
  have cr : Continuous r := (continuous_sphere_restrict hu.contDiffOn.continuousOn).sub
    ((firstHarmonic u).continuous.comp continuous_subtype_val)
  refine integral_mono (integrable_sphere_of_continuous 6 _ ((cr.inner continuous_const).pow 2))
    (integrable_sphere_of_continuous 6 _ (cr.norm.pow 2)) fun ξ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (r ξ) (f i)) 2
  rwa [sq_abs, f.norm_eq_one, mul_one] at h

end HarmonicMap
