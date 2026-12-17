module

public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Calculus.HomExt

/-!
# The harmonic-map equation: congruence and homogeneity

`IsHarmonicMapOn` only depends on the germ of the map: it transfers between maps that agree on
an open superset. For a degree-0 extension the equation on the unit sphere gives it off the origin.
-/

open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- `IsHarmonicMapOn` transfers between functions agreeing on an open superset of the set. -/
theorem isHarmonicMapOn_congr_of_eqOn_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f g : E → F} {s t : Set E} (hs : IsOpen s) (hfg : Set.EqOn f g s)
    (hts : t ⊆ s) (hg : IsHarmonicMapOn g t) : IsHarmonicMapOn f t := by
  intro x hx
  have hev : f =ᶠ[nhds x] g := hfg.eventuallyEq_of_mem (hs.mem_nhds (hts hx))
  have hlap : Laplacian.laplacian f x = Laplacian.laplacian g x :=
    (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
  have hgrad : gradNormSq f x = gradNormSq g x := by
    simp only [gradNormSq, hev.fderiv_eq]
  rw [hlap, hgrad, hfg (hts hx)]
  exact hg x hx

/-- The harmonic-map equation on the unit sphere propagates to all of `E \ {0}` for a degree-0
extension: both terms are homogeneous of degree `-2`. -/
theorem isHarmonicMapOn_homExt_compl_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u : E → F} (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set E))
    (hharm : IsHarmonicMapOn (homExt u) (Metric.sphere 0 1)) :
    IsHarmonicMapOn (homExt u) ({0}ᶜ : Set E) := by
  intro x hx
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  -- Write `x = ‖x‖ • ξ` with `ξ = ‖x‖⁻¹ • x` on the unit sphere; both terms of the equation are
  -- homogeneous of degree `-2`, so the sphere equation at `ξ` gives the equation at `x`.
  have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  set ξ : E := ‖x‖⁻¹ • x with hξ_def
  have hξ : ξ ≠ 0 := by
    rw [hξ_def]; exact smul_ne_zero (inv_ne_zero hr.ne') hx
  have hmem : ξ ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, hξ_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      inv_mul_cancel₀ hr.ne']
  have hxrξ : x = ‖x‖ • ξ := by
    rw [hξ_def, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have harm := hharm ξ hmem
  rw [hxrξ, laplacian_homExt_smul hu hr hξ, gradNormSq_homExt_smul hu hr hξ,
    homExt_smul_eq u hr ξ, mul_smul, ← smul_add, harm, smul_zero]

end HarmonicMap
