module

public import HarmonicMap.SixSphere.SelfModeVector
public import HarmonicMap.SixSphere.SelfModeParseval
import HarmonicMap.SixSphere.SelfModeFirst
import HarmonicMap.SixSphere.SelfModeZero
import HarmonicMap.SixSphere.SelfModeLinear
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The degree-two lowering projection

III.2C.1, `main.tex` lines 11249–11275. The zero-degree contraction
comes from the mean of the field. Subtracting it from the degree-one
scalar projection gives the lowering coordinate Y.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



/-- The degree-zero contraction is the linear form of the mean. -/
theorem self_mode_vector_mean {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let F := ∫ η : 𝕋, b η ∂σ
    let b₀ := fun k => harmonicProj 5 0 (fun η : 𝕋 => b η k)
    ⇑(∑ k, degreeStep 5 1 k (b₀ k)) =ᵐ[σ] fun η => ⟪(η : 𝔽), F⟫ := by
  intro F b₀
  have h₀ (k) : b₀ k ∈ sphericalHarmonic 5 0 := harmonicProj_mem _ _ _
  have he (k) : ⇑(b₀ k) =ᵐ[σ] fun _ => F k := by
    let P : 𝔽 →L[ℝ] ℝ := EuclideanSpace.proj k
    have hi := integrable_sphere_of_continuous 5 _ hb
    have h : MemLp (fun η : 𝕋 => b η k) 2 σ :=
      memLp_of_continuous_sphere (P.continuous.comp hb)
    exact (self_mode_mean h).trans (Filter.Eventually.of_forall fun _ =>
      P.integral_comp_comm hi)
  let X := fun k => sphereMul 5 (EuclideanSpace.single k 1) (b₀ k)
  have hx (k) : ⇑(X k) =ᵐ[σ] fun η => F k * (η : 𝔽) k := by
    filter_upwards [coeFn_sphereMul 5 (EuclideanSpace.single k 1) (b₀ k), he k] with η h₁ h₂
    simp only [X, h₁, h₂, EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_comm]
  rw [← (self_mode_zero h₀).2.1]
  filter_upwards [Lp.coeFn_fun_finsetSum univ X, ae_all_iff.mpr hx] with η h₁ h₂
  change (∑ k, X k) η = ⟪(η : 𝔽), F⟫
  rw [h₁, PiLp.inner_apply]
  exact sum_congr rfl fun k _ => by simp only [h₂, RCLike.inner_apply, conj_trivial]

/-- The degree-two contraction in the normalization of the lowering vector. -/
theorem self_mode_vector_q {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let F := ∫ η : 𝕋, b η ∂σ
    let G := ∫ η : 𝕋, (⟪(η : 𝔽), b η⟫ : ℝ) • (η : 𝔽) ∂σ
    let Y := (Real.sqrt 5)⁻¹ • ((6 : ℝ) • G - F)
    let b₂ := fun k => harmonicProj 5 2 (fun η : 𝕋 => b η k)
    let q := ∑ k, degreeStep 5 1 k (b₂ k)
    ⇑q =ᵐ[σ] fun η => ⟪(η : 𝔽), Real.sqrt 5 • Y⟫ := by
  intro F G Y b₂ q
  let P := harmonicProj 5 1 fun η => ⟪(η : 𝔽), b η⟫
  let r := ∑ k, degreeStep 5 1 k (harmonicProj 5 0 (fun η : 𝕋 => b η k))
  have hp : P = r + q := self_mode_contraction_proj hb 0
  have hr : ⇑r =ᵐ[σ] fun η => ⟪(η : 𝔽), F⟫ :=
    self_mode_vector_mean hb
  have hP : ⇑P =ᵐ[σ] fun η => 6 * ⟪(η : 𝔽), G⟫ := (self_mode_first hb).1
  have hG : (6 : ℝ) • G = F + Real.sqrt 5 • Y := (self_mode_vector_dual hb Y).1
  rw [hp] at hP
  filter_upwards [hr, hP, Lp.coeFn_add r q] with η h₁ h₂ h₃
  have h := congrArg (fun v : 𝔽 => (⟪(η : 𝔽), v⟫ : ℝ)) hG
  simp only [real_inner_smul_right, inner_add_right] at h
  rw [h₃, Pi.add_apply, h₁, h] at h₂
  rw [real_inner_smul_right]
  exact add_left_cancel h₂

/-- The lowering projection of degree two and first mass of (2C.1). -/
theorem self_mode_vector_projection {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let F := ∫ η : 𝕋, b η ∂σ
    let G := ∫ η : 𝕋, (⟪(η : 𝔽), b η⟫ : ℝ) • (η : 𝔽) ∂σ
    let Y := (Real.sqrt 5)⁻¹ • ((6 : ℝ) • G - F)
    let b₂ := fun k => harmonicProj 5 2 (fun η : 𝕋 => b η k)
    let q := ∑ k, degreeStep 5 1 k (b₂ k)
    let v := Real.sqrt (5 / 6)
    let L := fun k => v⁻¹ • degreeStep 5 2 k (v⁻¹ • q)
    let H := fun w : 𝔽 => (Real.sqrt 5)⁻¹ • ((6 * ⟪w, Y⟫) • w - Y)
    (∀ k, ⇑(L k) =ᵐ[σ] fun η => H η k) ∧
      ‖harmonicProj 5 1 (fun η => ⟪(η : 𝔽), b η⟫)‖ ^ 2 =
        ‖F + Real.sqrt 5 • Y‖ ^ 2 / 6 := by
  intro F G Y b₂ q v L H
  have hG : (6 : ℝ) • G = F + Real.sqrt 5 • Y := (self_mode_vector_dual hb Y).1
  refine ⟨fun k => ?_, ?_⟩
  · have h₁ : v⁻¹ * v⁻¹ = 6 / 5 := by
      rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 6)]
      norm_num
    have hq : ⇑q =ᵐ[σ] fun η => ⟪(η : 𝔽), Real.sqrt 5 • Y⟫ :=
      self_mode_vector_q hb
    unfold L
    rw [map_smul, smul_smul, h₁]
    filter_upwards [self_mode_linear_step hq k,
      Lp.coeFn_smul (6 / 5 : ℝ) (degreeStep 5 2 k q)] with η h₂ h₃
    rw [h₃, Pi.smul_apply, smul_eq_mul, h₂, real_inner_smul_right]
    simp only [H, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have h₄ : (Real.sqrt 5)⁻¹ = Real.sqrt 5 / 5 := by
      field_simp
      norm_num
    rw [h₄]
    ring
  · rw [← hG]
    exact (self_mode_first hb).2

end HarmonicMap
