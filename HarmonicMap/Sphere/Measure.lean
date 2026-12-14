module

public import HarmonicMap.Defs.Link

/-!
# Basic facts about the normalized sphere measure

`sphereMeasure` is a probability measure; a smooth field with vanishing `L²` norm vanishes on the
sphere; a sphere-valued link has `∫ ‖u‖² = 1`.
-/

open MeasureTheory Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- The normalized sphere measure is a probability measure. -/
instance isProbabilityMeasure_sphereMeasure (d : ℕ) :
    IsProbabilityMeasure (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  refine ⟨?_⟩
  simp only [sphereMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

/-- A smooth field on `S^d` with `∫ ‖g‖² = 0` vanishes on the sphere. -/
theorem vanish_of_integral_normSq_zero (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h : ∫ ξ, ‖g ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g ξ = 0 := by
  -- The integrand `‖g ·‖²` is a non-negative continuous function on the (compact) sphere; since
  -- `sphereMeasure` is positive on nonempty open sets, a vanishing integral forces it to vanish
  -- everywhere (`integral_pos_of_integrable_nonneg_ne_zero`).
  -- Continuity of `g` on the sphere: `homExt g` is continuous off `0`, and agrees with `g` there.
  have hcont_g : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ↑ξ) := by
    have hcomp : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => homExt g ↑ξ) :=
      hg.continuousOn.comp_continuous continuous_subtype_val fun ξ =>
        ne_zero_of_mem_unit_sphere ξ
    refine hcomp.congr fun ξ => ?_
    change g (‖(↑ξ : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ • ↑ξ) = g ↑ξ
    rw [mem_sphere_zero_iff_norm.mp ξ.2, inv_one, one_smul]
  have hcont_f : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖g ↑ξ‖ ^ 2) :=
    hcont_g.norm.pow 2
  -- Integrability: the sphere subtype is compact and `sphereMeasure` is finite.
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hint_f : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖g ↑ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- `sphereMeasure` is positive on nonempty opens (a positive multiple of `volume.toSphere`).
  have : (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).IsOpenPosMeasure := by
    unfold sphereMeasure
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have hnn : 0 ≤ (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖g ↑ξ‖ ^ 2) :=
    fun ξ => sq_nonneg _
  intro ξ hξ
  by_contra hne
  have hx : (fun η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖g ↑η‖ ^ 2) ⟨ξ, hξ⟩ ≠ 0 := by
    change ‖g ξ‖ ^ 2 ≠ 0
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hpos : (0 : ℝ)
      < ∫ η, ‖g η‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_pos_of_integrable_nonneg_ne_zero hcont_f hint_f hnn hx
  rw [h] at hpos
  exact lt_irrefl 0 hpos

/-- A continuous function on the (compact) unit sphere subtype is integrable for the normalized
sphere measure. -/
theorem integrable_sphere_of_continuous (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) (hf : Continuous f) :
    Integrable f (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- The sphere subtype is compact, so `f` has compact support; a continuous compactly supported
  -- function is integrable for the finite `sphereMeasure` (a probability, hence finite-on-compacts,
  -- measure). The codomain `F` only needs to be pseudometrizable, so no completeness is required.
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The restriction to `S^d` of a field continuous off the origin is integrable for the
normalized sphere measure. -/
theorem integrable_sphere_of_continuousOn (d : ℕ) {G : Type*} [NormedAddCommGroup G]
    (φ : EuclideanSpace ℝ (Fin (d + 1)) → G)
    (hφ : ContinuousOn φ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => φ ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Every point of the unit sphere is nonzero, so `φ` restricted to the sphere subtype is the
  -- composition of `φ` (continuous on `{0}ᶜ`) with the continuous inclusion `↑ : S^d → ℝⁿ⁺¹`.
  -- A continuous function on the compact sphere subtype is integrable for the finite measure.
  have hcont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => φ ↑ξ) :=
    hφ.comp_continuous continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ
  exact integrable_sphere_of_continuous d _ hcont

/-- The restriction to `S^d` of a scalar field whose degree-0 extension is continuous off the
origin is in `L²` of the normalized sphere measure. -/
theorem memLp_sphere_of_continuousOn_homExt (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContinuousOn (homExt g) {0}ᶜ) :
    MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- `g` restricted to the unit-sphere subtype is continuous: `homExt g` is continuous off `0` and
  -- agrees with `g` on the sphere (where `‖ξ‖ = 1`). A continuous function on the compact sphere
  -- subtype is in `L²` for the finite `sphereMeasure`.
  have hcont_g : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ↑ξ) := by
    have hcomp : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => homExt g ↑ξ) :=
      hg.comp_continuous continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ
    refine hcomp.congr fun ξ => ?_
    change g (‖(↑ξ : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ • ↑ξ) = g ↑ξ
    rw [mem_sphere_zero_iff_norm.mp ξ.2, inv_one, one_smul]
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hcont_g.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A smooth link `u : S^d → S^k` has `∫ ‖u‖² = 1` for the normalized measure. -/
theorem sphere_integral_normSq_one (d k : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) :
    ∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 1 := by
  -- On the unit sphere `u` takes values in `S^k`, so `‖u ξ‖ = 1`; hence the integrand is the
  -- constant `1`, and `sphereMeasure` is a probability measure, so the integral is `1`.
  have h1 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ‖u ↑ξ‖ ^ 2 = 1 := fun ξ => by
    rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ↑ξ ξ.2), one_pow]
  simp only [h1, integral_const, probReal_univ, one_smul]

/-- Rescaling the raw polar sphere integral: `∫ f ∂(volume.toSphere) = M ∫ f dσ` with
`M = volume.toSphere.real univ`. -/
theorem integral_toSphere_eq_real_smul_sphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [Nontrivial E] (f : sphere (0 : E) 1 → ℝ) :
    ∫ ξ, f ξ ∂(volume : Measure E).toSphere
      = ((volume : Measure E).toSphere.real Set.univ) * ∫ ξ, f ξ ∂(sphereMeasure E) := by
  -- `sphereMeasure E = (μ univ)⁻¹ • μ` with `μ = volume.toSphere`; `integral_smul_measure` turns
  -- the right integral into `(μ univ)⁻¹.toReal • ∫ f dμ`, and `M · (μ univ)⁻¹.toReal = 1` since
  -- `M = (μ univ).toReal` is a nonzero real (`μ univ` is neither `0` nor `∞`).
  have hne : (volume : Measure E).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have htop : (volume : Measure E).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  have h0 : ((volume : Measure E).toSphere Set.univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨hne, htop⟩
  rw [sphereMeasure, integral_smul_measure, smul_eq_mul, measureReal_def, ENNReal.toReal_inv,
    ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

end HarmonicMap
