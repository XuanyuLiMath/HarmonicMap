module

public import HarmonicMap.Defs.CurrentOperator
import HarmonicMap.SixSphere.ExteriorTail
import HarmonicMap.Sphere.ParityParts

/-!
# Parseval for the angular contraction

III.2C.1, `main.tex` lines 11249–11276. The positive-degree part of
the contraction with the angular unit vector pairs the raising and
lowering contributions before taking the squared norm in (2C.1).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

/-- Degree zero is represented by the mean for any square-integrable scalar. -/
theorem self_mode_mean {g : 𝕋 → ℝ} (hg : MemLp g 2 σ) :
    ⇑(harmonicProj 5 0 g) =ᵐ[σ] fun _ => ∫ η, g η ∂σ := by
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕋 => (1 : ℝ))
  have hone : ⇑one =ᵐ[σ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 5 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  have hn : ‖one‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hone hone]
    simp
  have hm : ⟪one, harmonicProj 5 0 g⟫ = ∫ η, g η ∂σ := by
    rw [harmonicProj_of_ae_eq hg.coeFn_toLp.symm, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr h₀, inner_eq_integral_of_aeeq _ _ hone hg.coeFn_toLp]
    simp
  have hp := harmonicProj_mem 5 0 g
  rw [sphericalHarmonic_zero_eq] at hp
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c • one = harmonicProj 5 0 g := Submodule.mem_span_singleton.mp hp
  rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, mul_one] at hm
  rw [← hc]
  filter_upwards [Lp.coeFn_smul c one, hone] with η h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, mul_one, hm]

private theorem mode_constant {g : 𝕋 → ℝ} (hg : MemLp g 2 σ) :
    ‖harmonicProj 5 0 g‖ ^ 2 = (∫ η, g η ∂σ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,
    inner_eq_integral_of_aeeq _ _ (self_mode_mean hg) (self_mode_mean hg)]
  simp [sq]

private theorem mode_positive_series {g : 𝕋 → ℝ} (hg : Continuous g) :
    HasSum (fun i : ℕ => ‖harmonicProj 5 (i + 1) g‖ ^ 2)
      ((∫ η, g η ^ 2 ∂σ) - (∫ η, g η ∂σ) ^ 2) := by
  have h := memLp_of_continuous_sphere hg
  have hs := hasSum_inner_starProjection (h.toLp _) (h.toLp _)
  simp only [← harmonicProj_of_ae_eq h.coeFn_toLp.symm, real_inner_self_eq_norm_sq,
    norm_sq_toLp_eq_integral h, Real.norm_eq_abs, sq_abs] at hs
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one, mode_constant h] at ht
  exact ht

/-- Only adjacent vector degrees enter each positive scalar projection. -/
theorem self_mode_contraction_proj {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) (i : ℕ) :
    let bₙ := fun j a => harmonicProj 5 j (fun η : 𝕋 => b η a)
    let G := fun w : 𝔽 => (⟪w, b w⟫ : ℝ)
    harmonicProj 5 (i + 1) (fun η : 𝕋 => G η) =
      (∑ a, degreeStep 5 (i + 1) a (bₙ i a)) +
      (∑ a, degreeStep 5 (i + 1) a (bₙ (i + 2) a)) := by
  intro bₙ G
  have hm (a : Fin (5 + 1)) : MemLp (fun η : 𝕋 => b η a) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hb)
  let φ := fun a => (hm a).toLp _
  have hφ (a : Fin (5 + 1)) : (fun η : 𝕋 => b η a) =ᵐ[σ] φ a := (hm a).coeFn_toLp.symm
  have hp : harmonicProj 5 (i + 1) (fun η : 𝕋 => G η) =
      contractStep (i + 1) (ContinuousLinearMap.id ℝ 𝔽) φ :=
    harmonicProj_contract (i + 1) (ContinuousLinearMap.id ℝ 𝔽) (g := fun η => b η) hφ
  rw [hp, contractStep, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensorStep, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  unfold bₙ
  rw [harmonicProj_of_ae_eq (hφ a), harmonicProj_of_ae_eq (hφ a)]
  exact dirStep_eq_neighbours i (EuclideanSpace.single a 1) (φ a)

/-- The contraction identity (2C.1) in the original raising and lowering coordinates. -/
theorem self_mode_parseval {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let bₙ := fun i a => harmonicProj 5 i (fun η : 𝕋 => b η a)
    let G := fun w : 𝔽 => (⟪w, b w⟫ : ℝ)
    HasSum (fun i : ℕ => ‖(∑ a, degreeStep 5 (i + 1) a (bₙ i a)) +
      (∑ a, degreeStep 5 (i + 1) a (bₙ (i + 2) a))‖ ^ 2)
      ((∫ η : 𝕋, G η ^ 2 ∂σ) - (∫ η : 𝕋, G η ∂σ) ^ 2) := by
  intro bₙ G
  have hG : Continuous fun η : 𝕋 => G η := continuous_subtype_val.inner hb
  refine (mode_positive_series hG).congr_fun fun i => ?_
  exact congrArg (fun x : 𝓛 => ‖x‖ ^ 2) (self_mode_contraction_proj hb i).symm

end HarmonicMap
