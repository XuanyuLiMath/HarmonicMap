module

public import HarmonicMap.SixSphere.SelfG12OffBound
import HarmonicMap.Sphere.Isometry

/-!
# Reflection of the two mean pairings in (G18)

III.1.26, `main.tex` lines 10173–10190. The scalar multiplier is even
in the last axis and the skew multiplier uses only the first six axes.
Both pairings therefore see just the even part of the input.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝕊" => sphere (0 : 𝔼) 1

private theorem eighteen_integral_average (R : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (F G : 𝔼 → ℝ)
    (hF : Continuous fun ξ : 𝕊 => F ξ)
    (hG : ∀ ξ ∈ 𝕊, G ξ = (2 : ℝ)⁻¹ * (F ξ + F (R ξ))) :
    (∫ ξ, G ξ ∂μ) = ∫ ξ, F ξ ∂μ := by
  have hi := integrable_sphere_of_continuous 6 _ hF
  have hi' := (integrable_comp_isometry_iff R F).mpr hi
  calc
    _ = ∫ ξ, (2 : ℝ)⁻¹ * (F ξ + F (R ξ)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => hG ξ ξ.property)
    _ = _ := by
      rw [integral_const_mul, integral_add hi hi', sphere_integral_comp_isometry R F]
      ring

private theorem eighteen_skew_even (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (v : 𝔼)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hb₇ : ∀ i, b i (Fin.last 6) = 0) (R : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    (he : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ = (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫) :
    let Z := fun ξ : 𝔼 => Real.sqrt 63 • ∑ h,
      (∑ i, b i h * ⟪v, f i⟫ * ⟪ξ, e i⟫ * ⟪ξ, e h⟫) • f h
    ∀ ξ : 𝔼, Z (R ξ) = Z ξ := by
  intro Z ξ
  have h₇ (h) : b (Fin.last 6) h = 0 := by rw [hb, hb₇, neg_zero]
  unfold Z
  refine congrArg (fun z : 𝔼 => Real.sqrt 63 • z) (sum_congr rfl fun h _ => ?_)
  refine congrArg (fun t : ℝ => t • f h) (sum_congr rfl fun i _ => ?_)
  by_cases hi : Fin.last 6 = i
  · subst i
    simp only [h₇, zero_mul]
  by_cases hh : Fin.last 6 = h
  · subst h
    simp only [hb₇, zero_mul]
  rw [he ξ i, he ξ h, ite_eq_right hi, ite_eq_right hh, one_mul, one_mul]

/-- The even part of the input controls both the scalar and the skew mean pairings. -/
theorem self_g_eighteen_even_mean (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (v : 𝔼)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1) (hb₇ : ∀ i, b i (Fin.last 6) = 0)
    (p : 𝔼 → 𝔼) (hp : Continuous fun ξ : 𝕊 => p ξ)
    (g : 𝔼 → ℝ) (hg : Continuous fun ξ : 𝕊 => g ξ) (c : ℝ) (hc : 0 ≤ c)
    (R : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    (he : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ = (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (hgR : ∀ ξ ∈ 𝕊, g (R ξ) = g ξ) :
    let Z := fun ξ : 𝔼 => Real.sqrt 63 • ∑ h,
      (∑ i, b i h * ⟪v, f i⟫ * ⟪ξ, e i⟫ * ⟪ξ, e h⟫) • f h
    ((∫ ξ, g ξ * ⟪p ξ, v⟫ ∂μ) + c * |∫ ξ, ⟪Z ξ, p ξ⟫ ∂μ|) ^ 2 ≤
      ((∫ ξ, g ξ ^ 2 ∂μ) + c ^ 2) *
        (‖v‖ ^ 2 * ∫ ξ, ‖(2 : ℝ)⁻¹ • (p ξ + p (R ξ))‖ ^ 2 ∂μ) := by
  intro Z
  let P := fun ξ : 𝔼 => (2 : ℝ)⁻¹ • (p ξ + p (R ξ))
  have hρ (ξ : 𝕊) : R ξ ∈ 𝕊 := by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp ξ.property
  have hR : Continuous fun ξ : 𝕊 => p (R ξ) :=
    hp.comp ((R.continuous.comp continuous_subtype_val).subtype_mk hρ)
  have hP : Continuous fun ξ : 𝕊 => P ξ :=
    (continuous_const (y := (2 : ℝ)⁻¹)).smul (hp.add hR)
  have hZ : Continuous fun ξ : 𝕊 => Z ξ := by
    have hcoord (i) : Continuous fun ξ : 𝕊 => ⟪(ξ : 𝔼), e i⟫ :=
      continuous_subtype_val.inner continuous_const
    have hcol (h) : Continuous fun ξ : 𝕊 =>
        ∑ i, b i h * ⟪v, f i⟫ * ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e h⟫ :=
      continuous_finsetSum _ fun i _ => (continuous_const.mul (hcoord i)).mul (hcoord h)
    have hsum : Continuous fun ξ : 𝕊 => ∑ h,
        (∑ i, b i h * ⟪v, f i⟫ * ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e h⟫) • f h :=
      continuous_finsetSum _ fun h _ => (hcol h).smul continuous_const
    exact (continuous_const (y := Real.sqrt 63)).smul hsum
  have hs : (∫ ξ, g ξ * ⟪P ξ, v⟫ ∂μ) = ∫ ξ, g ξ * ⟪p ξ, v⟫ ∂μ := by
    refine eighteen_integral_average R (fun ξ => g ξ * ⟪p ξ, v⟫) (fun ξ => g ξ * ⟪P ξ, v⟫)
      (hg.mul (hp.inner continuous_const)) ?_
    intro ξ hξ
    unfold P
    rw [hgR ξ hξ, real_inner_smul_left, inner_add_left]
    ring
  have hz : (∫ ξ, ⟪Z ξ, P ξ⟫ ∂μ) = ∫ ξ, ⟪Z ξ, p ξ⟫ ∂μ := by
    refine eighteen_integral_average R (fun ξ => ⟪Z ξ, p ξ⟫) (fun ξ => ⟪Z ξ, P ξ⟫)
      (hZ.inner hp) ?_
    intro ξ _
    have hz' : Z (R ξ) = Z ξ := eighteen_skew_even e f v hb hb₇ R he ξ
    unfold P
    rw [hz', real_inner_smul_right, inner_add_right]
  rw [← hs, ← hz]
  exact self_g_twelve_off_bound e f v hb hb' P hP g hg c hc

end HarmonicMap
