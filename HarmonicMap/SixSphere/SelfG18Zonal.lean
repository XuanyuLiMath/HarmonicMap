module

public import HarmonicMap.SixSphere.SelfG17Zonal
public import HarmonicMap.SixSphere.SelfG18Parity
import HarmonicMap.Sphere.QuadraticClasses

/-!
# Separating the zonal and odd quadratic masses

III.1.25–26, `main.tex` lines 9948–9970 and 10149–10164. The centered
square on the seventh axis is unchanged by reflection. Apply the zonal
estimate to the even component and retain the full odd mass.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem eighteen_zonal_cs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗᵢ[ℝ] V) {v : V} (ht : T v = v) (hn : ‖v‖ ^ 2 = 4 / 147) (p : V) :
    (3 / 16 * 14 ^ 2) * ⟪v, p⟫ ^ 2 ≤ ‖(2 : ℝ)⁻¹ • (p + T p)‖ ^ 2 := by
  have h := T.inner_map_map v p
  rw [ht] at h
  have hp : ⟪v, (2 : ℝ)⁻¹ • (p + T p)⟫ = ⟪v, p⟫ := by
    rw [real_inner_smul_right, inner_add_right, h]
    ring
  have hcs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm v ((2 : ℝ)⁻¹ • (p + T p))) 2
  rw [sq_abs, hp, mul_pow, hn] at hcs
  linarith only [hcs]

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem eighteen_zonal_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (T : 𝓛 →ₗᵢ[ℝ] 𝓛) {v : 𝓛} (hv : v ∈ sphericalHarmonic 6 2)
    (ht : T v = v) (hn : ‖v‖ ^ 2 = 4 / 147) {q : 𝕊 → ℝ} (hq : Continuous q)
    (hae : ⇑v =ᵐ[μ] q) :
    let P := fun i => componentClass 2 u i
    3 / 16 * ‖(14 : ℝ) • (∫ ξ, q ξ • u ξ ∂μ)‖ ^ 2 ≤
      ∑ i, ‖(2 : ℝ)⁻¹ • (P i + T (P i))‖ ^ 2 := by
  intro P
  have hc : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hi : Integrable (fun ξ : 𝕊 => q ξ • u ξ) μ :=
    integrable_sphere_of_continuous 6 _ (hq.smul hc)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq,
    ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm : MemLp (fun ξ : 𝕊 => u ξ i) 2 μ :=
    ((EuclideanSpace.proj i).continuous.comp hc).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp : (∫ ξ, q ξ • u ξ ∂μ) i = ⟪v, P i⟫ := by
    unfold P componentClass
    rw [harmonicProj_of_ae_eq hm.coeFn_toLp.symm, inner_starProjection_of_mem hv,
      inner_eq_integral_of_aeeq _ _ hae hm.coeFn_toLp]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi).symm
  rw [hp]
  exact eighteen_zonal_cs T ht hn (P i)

/-- The zonal moment and the reflection-odd quadratic mass fit in the degree-two mass. -/
theorem self_g_eighteen_zonal {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (he : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : 𝓛, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(T φ) =ᵐ[μ] fun ξ => g (R ξ)) :
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P := fun i => componentClass 2 u i
    3 / 16 * ‖b‖ ^ 2 + (∑ i, ‖(2 : ℝ)⁻¹ • (P i - T (P i))‖ ^ 2) ≤ degreeMass u 2 := by
  intro b P
  let k := Fin.last 6
  let q := fun ξ : 𝕊 => ⟪(ξ : 𝔼), e k⟫ ^ 2 - 1 / 7
  obtain ⟨β, hβ, hae, -, -⟩ := exists_quadratic_classes e
  have hv : ⇑(β k k) =ᵐ[μ] q := by
    filter_upwards [hae k k] with ξ h
    rw [h, ite_eq_left rfl]
    unfold q
    rw [sq]
  have ht : T (β k k) = β k k := by
    apply Lp.ext
    refine (ha _ (fun ξ => ⟪ξ, e k⟫ ^ 2 - 1 / 7) hv).trans ?_
    filter_upwards [hv] with ξ hξ
    rw [hξ]
    simp [q, k, he]
  have hn : ‖β k k‖ ^ 2 = 4 / 147 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hv hv]
    exact self_zonal_norm (e k) (e.norm_eq_one k)
  have hq : Continuous q :=
    ((continuous_subtype_val.inner continuous_const).pow 2).sub continuous_const
  have hm : degreeMass u 2 = ∑ i, ‖P i‖ ^ 2 := degreeMass_eq u 2
  rw [hm, self_g_eighteen_parity_mass T P]
  exact add_le_add_left (eighteen_zonal_even hu T (hβ k k) ht hn hq hv) _

end HarmonicMap
