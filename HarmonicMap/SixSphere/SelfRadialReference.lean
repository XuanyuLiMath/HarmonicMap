module

public import HarmonicMap.SixSphere.SelfRadialIntegral
public import HarmonicMap.SixSphere.SelfRadialMoment
public import HarmonicMap.SixSphere.SelfHeightTransfer
public import HarmonicMap.SixSphere.SelfHeightMoments

/-!
# Radial average and the geometric displacement

III.1.24, `main.tex` lines 9895–9910. The squared-height marginal
evaluates the average radial length. The matched-frame formula then
identifies the geometric displacement in (G16).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : EuclideanSpace ℝ (Fin 7)) 1
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The reference moment for any unit direction in the source. -/
theorem self_radial_reference (a : 𝔼) (ha : ‖a‖ = 1) :
    (∫ ξ, Real.sqrt (1 - ⟪(ξ : 𝔼), a⟫ ^ 2) ∂μ) = 75 * Real.pi / 256 := by
  let X := fun ξ : 𝕊 => ⟪(ξ : 𝔼), a⟫ ^ 2
  have : CompactSpace 𝕊 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hx : Continuous X := (continuous_subtype_val.inner continuous_const).pow 2
  have hx' (ξ : 𝕊) : X ξ ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_real_inner_le_norm (ξ : 𝔼) a
    rw [ha, (mem_sphere_zero_iff_norm.mp ξ.property), one_mul] at h
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  exact (self_height_transfer hx hx' (self_height_moments a ha)
    (f := fun t => Real.sqrt (1 - t)) (continuous_const.sub continuous_id).sqrt).trans
      self_radial_integral

/-- The expression bounded in (G16) is the nonnegative geometric displacement. -/
theorem self_radial_displacement {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let M := (∑ i : Fin 6, α i.castSucc) / 7
    let r := fun ξ : 𝕊 => Real.sqrt (1 - ⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2)
    let t := fun ξ : 𝕊 => ∑ i : Fin 6, (⟪(ξ : 𝔼), e i.castSucc⟫ : ℝ) • f i.castSucc
    75 * Real.pi / 256 - M = (∫ ξ, r ξ * (1 - ⟪u ξ, (r ξ)⁻¹ • t ξ⟫) ∂μ) ∧
      0 ≤ 75 * Real.pi / 256 - M := by
  intro M r t
  rw [← self_radial_reference (e (Fin.last 6)) (e.norm_eq_one _)]
  exact (self_radial_moment hu hA).2

end HarmonicMap
