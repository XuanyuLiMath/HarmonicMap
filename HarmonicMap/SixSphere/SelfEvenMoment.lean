module

public import HarmonicMap.SixSphere.SelfEvenRadial
public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RoundHarmonics
import HarmonicMap.SixSphere.CubicMoments
import HarmonicMap.Sphere.ProjectionParity
import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Sphere.QuadraticClasses
import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Link.ArrayCurrent
import HarmonicMap.Analysis.BandOperator
import HarmonicMap.Analysis.L2Parseval
import Mathlib.Tactic.Ring

/-!
# The mean and zonal moments in the target frame

III.3C.4, `main.tex` lines 12600–12629. Test the quadratic projection
against a centered coordinate square. The diagonal entry is unchanged
by passage to the reflection-even field.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem even_moment_scalar (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 7)
    (g : 𝕊 → ℝ) (hg : Continuous g) :
    selfEvenEntry e (harmonicProj 6 2 g) i i =
      Real.sqrt (63 / 2) * ∫ ξ, (⟪(ξ : 𝔼), e i⟫ ^ 2 - 1 / 7) * g ξ ∂μ := by
  obtain ⟨β, hβ, hae, -⟩ := exists_quadratic_classes e
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  have hz : ⟪one, harmonicProj 6 2 g⟫ = 0 :=
    sphericalHarmonic_orthogonalFamily 6 (by decide : 0 ≠ 2) ⟨_, h₀⟩ ⟨_, harmonicProj_mem _ _ _⟩
  have hc : ⇑(β i i) =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫ ^ 2 - 1 / 7 := by
    filter_upwards [hae i i] with ξ h
    rw [h, ite_eq_left rfl, sq]
  have hq : ⇑(β i i + (1 / 7 : ℝ) • one) =ᵐ[μ] fun ξ =>
      ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e i⟫ := by
    filter_upwards [Lp.coeFn_add (β i i) ((1 / 7 : ℝ) • one), Lp.coeFn_smul (1 / 7 : ℝ) one,
      hc, hone] with ξ h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄, mul_one, sub_add_cancel, sq]
  have hm := memLp_of_continuous_sphere hg
  unfold selfEvenEntry
  rw [← inner_eq_integral_of_aeeq _ (harmonicProj 6 2 g) hq Filter.EventuallyEq.rfl,
    inner_add_left, real_inner_smul_left, hz, mul_zero, add_zero,
    harmonicProj_of_ae_eq hm.coeFn_toLp.symm, inner_starProjection_of_mem (hβ i i),
    inner_eq_integral_of_aeeq _ _ hc hm.coeFn_toLp]

private theorem even_moment_vector {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 7) (w : 𝔼) :
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e i⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    selfEvenEntry e (harmonicProj 6 2 (fun ξ => ⟪u ξ, w⟫)) i i =
      Real.sqrt (63 / 2) / 14 * ⟪b, w⟫ := by
  intro b
  let q := fun ξ : 𝕊 => (⟪(ξ : 𝔼), e i⟫ : ℝ) ^ 2 - 1 / 7
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cq : Continuous q :=
    ((continuous_subtype_val.inner continuous_const).pow 2).sub continuous_const
  have hi : Integrable (fun ξ : 𝕊 => q ξ • u ξ) μ :=
    integrable_sphere_of_continuous 6 _ (cq.smul cu)
  have hb : ⟪b, w⟫ = 14 * ∫ ξ, q ξ * ⟪u ξ, w⟫ ∂μ := by
    change ⟪(14 : ℝ) • (∫ ξ, q ξ • u ξ ∂μ), w⟫ = _
    rw [real_inner_smul_left, real_inner_comm, ← integral_inner hi]
    refine congrArg ((14 : ℝ) * ·) (integral_congr_ae (ae_of_all _ fun ξ => ?_))
    change ⟪w, q ξ • u ξ⟫ = q ξ * ⟪u ξ, w⟫
    rw [real_inner_smul_right, real_inner_comm]
  rw [even_moment_scalar e i _ (cu.inner continuous_const), hb]
  unfold q
  ring

/-- Coordinate formulas for both moments of the reflection-even comparison. -/
theorem self_even_moment {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let V := fun j r => harmonicProj 6 j (fun ξ => ⟪u ξ, f r⟫)
    let E := selfRadialEven T (V 2)
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    ∀ r, (⇑(V 0 r) =ᵐ[μ] fun _ => ⟪sphereAverage u, f r⟫) ∧
      selfEvenEntry e (E r) (Fin.last 6) (Fin.last 6) = Real.sqrt (63 / 2) / 14 * ⟪b, f r⟫ := by
  intro V E b r
  constructor
  · unfold V
    rw [harmonicProj_inner_const 0 hu.contDiffOn]
    filter_upwards [eta_ae (u := u) 0 (f r), harmonicPart_zero hu] with ξ h₁ h₂
    rw [h₁, h₂]
  · have hV (i) : V 2 i ∈ sphericalHarmonic 6 2 := harmonicProj_mem _ _ _
    obtain ⟨he, -, ho, -, ho'⟩ := self_even_radial e hT h₀ hm hV
    have hv : selfEvenEntry e (V 2 r) (Fin.last 6) (Fin.last 6) =
        Real.sqrt (63 / 2) / 14 * ⟪b, f r⟫ := even_moment_vector hu e (Fin.last 6) (f r)
    rw [he, Pi.add_apply, self_even_entry_add_lp,
      self_even_entry_odd e hT h₀ hm (ho r) (ho' r) _ _ Iff.rfl, add_zero] at hv
    exact hv

end HarmonicMap
