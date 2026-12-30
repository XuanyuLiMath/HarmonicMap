module

public import HarmonicMap.SixSphere.DegreeCoupling
import HarmonicMap.SixSphere.LinkScalars
import HarmonicMap.SixSphere.TestSlopes
import HarmonicMap.Sphere.QuadraticClasses

/-!
# The zonal quadratic moment for (G17)

III.1.25, `main.tex` lines 9948–9970 and 10018–10033. The centered
square in the seventh direction belongs to degree two and has squared
norm `4 / 147`. Pair it with each component of the link and use the
degree-two mass bound before passing to normalized variables.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The squared norm of the centered coordinate square on the six-sphere. -/
theorem self_zonal_norm (a : 𝔼) (ha : ‖a‖ = 1) :
    let q := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) ^ 2
    (∫ ξ, (q ξ - 1 / 7) * (q ξ - 1 / 7) ∂μ) = 4 / 147 := by
  intro q
  have hq : Continuous q := (continuous_subtype_val.inner continuous_const).pow 2
  have hq₁ : (∫ ξ, q ξ ∂μ) = 1 / 7 := by
    unfold q
    simp_rw [sq]
    rw [sphere_inner_moment 6, real_inner_self_eq_norm_sq, ha]
    norm_num
  have hq₂ : (∫ ξ, q ξ * q ξ ∂μ) = 3 / 63 := by
    unfold q
    rw [integral_inner_sq_mul_inner_sq, real_inner_self_eq_norm_sq, ha]
    norm_num
  have i₁ := (integrable_sphere_of_continuous 6 _ hq).const_mul (2 / 7 : ℝ)
  have i₂ : Integrable (fun ξ => q ξ * q ξ) μ :=
    integrable_sphere_of_continuous 6 _ (hq.mul hq)
  have i₃ : Integrable (fun ξ => q ξ * q ξ - 2 / 7 * q ξ) μ := i₂.sub i₁
  have he (ξ : 𝕊) : (q ξ - 1 / 7) * (q ξ - 1 / 7) =
      q ξ * q ξ - 2 / 7 * q ξ + 1 / 49 := by ring
  simp_rw [he]
  rw [integral_add i₃ (integrable_const _), integral_sub i₂ i₁,
    integral_const_mul, integral_const, hq₁, hq₂]
  norm_num

private theorem zonal_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 7) :
    let q := fun ξ : 𝕊 => (⟪(ξ : 𝔼), e i⟫ : ℝ) ^ 2 - 1 / 7
    3 / 16 * ‖(14 : ℝ) • (∫ ξ, q ξ • u ξ ∂μ)‖ ^ 2 ≤ degreeMass u 2 := by
  intro q
  obtain ⟨β, hβ, hae, -, -⟩ := exists_quadratic_classes e
  have he : ⇑(β i i) =ᵐ[μ] q := by
    filter_upwards [hae i i] with ξ h
    rw [h, ite_eq_left rfl]
    unfold q
    rw [sq]
  have hn : ‖β i i‖ ^ 2 = 4 / 147 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
    exact self_zonal_norm (e i) (e.norm_eq_one i)
  have hc : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hq : Continuous q :=
    ((continuous_subtype_val.inner continuous_const).pow 2).sub continuous_const
  have hi : Integrable (fun ξ : 𝕊 => q ξ • u ξ) μ :=
    integrable_sphere_of_continuous 6 _ (hq.smul hc)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq,
    degreeMass_eq, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hm : MemLp (fun ξ : 𝕊 => u ξ α) 2 μ :=
    ((EuclideanSpace.proj α).continuous.comp hc).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let P := harmonicProj 6 2 fun ξ => u ξ α
  have hp : (∫ ξ, q ξ • u ξ ∂μ) α = ⟪β i i, P⟫ := by
    unfold P
    rw [harmonicProj_of_ae_eq hm.coeFn_toLp.symm, inner_starProjection_of_mem (hβ i i),
      inner_eq_integral_of_aeeq _ _ he hm.coeFn_toLp]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm hi).symm
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (β i i) P) 2
  rw [sq_abs, mul_pow, hn] at hcs
  rw [hp]
  change _ ≤ ‖P‖ ^ 2
  linarith only [hcs]

/-- The zonal mass is bounded by the total degree-two mass, which is at
most the entire mass outside the first harmonic. -/
theorem self_g_seventeen_zonal {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (x : Fin 7 → ℝ)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    3 / 16 * ‖b‖ ^ 2 ≤ D.s * (D.z * D.q 2) ∧ D.z * D.q 2 ≤ D.w := by
  intro D b
  have hs₀ : 0 < D.s := hs
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  have he : D.z * D.q 2 = degreeMass u 2 / D.s := by
    change D.t / D.s * (degreeMass u 2 / D.t) = _
    field_simp
  rw [he, mul_div_cancel₀ _ hs₀.ne']
  exact ⟨zonal_projection hu e (Fin.last 6), div_le_div_of_nonneg_right
    ((degreeMass_two_le hu).trans (sub_le_self _ (sq_nonneg _))) hs₀.le⟩

end HarmonicMap
