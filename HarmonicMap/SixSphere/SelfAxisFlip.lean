module

public import HarmonicMap.Sphere.Isometry
public import HarmonicMap.Sphere.DirStep
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Reflection in one coordinate of the singular frame

III.1.26, `main.tex` lines 10158–10181. Reflect the last axis and
pull back scalar functions by this involution. In the frame, the
pullback commutes with the first six coordinate multipliers and
anticommutes with the seventh.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The coordinate sign change in a prescribed orthonormal frame. -/
theorem self_axis_flip (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 7) :
    ∃ R : 𝔼 ≃ₗᵢ[ℝ] 𝔼, Function.Involutive R ∧
      ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ = (if k = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫ := by
  let K := Submodule.span ℝ ({e k} : Set 𝔼)
  refine ⟨Kᗮ.reflection, Submodule.reflection_involutive _, ?_⟩
  intro ξ i
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    e.norm_eq_one, RCLike.ofReal_one, one_pow, div_one, two_smul, inner_neg_left,
    inner_sub_left, inner_add_left, real_inner_smul_left, e.inner_eq_ite, real_inner_comm ξ (e k)]
  split_ifs with h
  · subst i
    ring
  · ring

private theorem axis_measure (R : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    (ρ : 𝕊 → 𝕊) (hρ : ∀ ξ, (ρ ξ : 𝔼) = R ξ) (hm : Measurable ρ) :
    MeasurePreserving ρ μ μ := by
  classical
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  let F : 𝔼 → ℝ := fun x => if hx : x ∈ sphere (0 : 𝔼) 1 then
    s.indicator (1 : 𝕊 → ℝ) ⟨x, hx⟩ else 0
  have hf (ξ : 𝕊) : F ξ = s.indicator (1 : 𝕊 → ℝ) ξ := by
    unfold F
    rw [dite_eq_left ξ.property]
  have he (ξ : 𝕊) : F (R ξ) = (ρ ⁻¹' s).indicator (1 : 𝕊 → ℝ) ξ := by
    rw [← hρ ξ, hf (ρ ξ)]
    simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
  have h := sphere_integral_comp_isometry R F
  simp_rw [he, hf] at h
  rw [integral_indicator_one (hs.preimage hm), integral_indicator_one hs] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp h

/-- The pullback is an involutive isometry on real square-integrable functions. -/
theorem self_axis_pullback {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} (hr : Function.Involutive R)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (σ : Fin 7 → ℝ)
    (he : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ = σ i * ⟪ξ, e i⟫) :
    ∃ T : 𝓛 →ₗᵢ[ℝ] 𝓛, Function.Involutive T ∧
      (∀ φ : 𝓛, ∀ f : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => f ξ) →
        ⇑(T φ) =ᵐ[μ] fun ξ => f (R ξ)) ∧
      ∀ i φ, T (sphereMul 6 (e i) φ) = σ i • sphereMul 6 (e i) (T φ) := by
  let ρ : 𝕊 → 𝕊 := fun ξ => ⟨R ξ, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp ξ.property⟩
  have hm : Measurable ρ :=
    (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  have hρ := axis_measure R ρ (fun _ => rfl) hm
  let T : 𝓛 →ₗᵢ[ℝ] 𝓛 := Lp.compMeasurePreservingₗᵢ ℝ ρ hρ
  have ht (φ : 𝓛) : ⇑(T φ) =ᵐ[μ] ⇑φ ∘ ρ := Lp.coeFn_compMeasurePreserving φ hρ
  refine ⟨T, ?_, ?_, ?_⟩
  · intro φ
    apply Lp.ext
    filter_upwards [ht (T φ), hρ.quasiMeasurePreserving.ae (ht φ)] with ξ h h'
    have hx : ρ (ρ ξ) = ξ := Subtype.ext (hr ξ)
    exact h.trans (h'.trans (congrArg φ hx))
  · intro φ f h
    exact (ht φ).trans (hρ.quasiMeasurePreserving.ae h)
  · intro i φ
    apply Lp.ext
    filter_upwards [ht (sphereMul 6 (e i) φ), ht φ,
      hρ.quasiMeasurePreserving.ae (coeFn_sphereMul 6 (e i) φ),
      Lp.coeFn_smul (σ i) (sphereMul 6 (e i) (T φ)),
      coeFn_sphereMul 6 (e i) (T φ)] with ξ h h' h₁ h₂ h₃
    rw [h, Function.comp_apply, h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃, h']
    change ⟪R (ξ : 𝔼), e i⟫ * φ (ρ ξ) = _
    rw [he, mul_assoc]
    rfl

end HarmonicMap
