module

public import HarmonicMap.SixSphere.SelfAWTwoAxis
public import Mathlib.Analysis.Normed.Module.Normalize
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# The centered quadratic interaction on an angular slice

III.4C.3, (4C.3), `main.tex` lines 14709–14715 and 14808–14818.
The trace-free quadratic has mean zero, so the mixed term pairs the
angular mean with the degree-two projection alone.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The mean and degree-two pair in the quadratic multiplier integral of (4C.3). -/
theorem self_aw_three_slice (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    {y : 𝕋 → ℝ} (hy : Continuous y) :
    let Θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫
    let ψ := harmonicProj 5 2 Θ
    let Y := ∫ η, y η ∂σ
    (∫ η, Θ η * y η ^ 2 ∂σ) = (∫ η, Θ η * (y η - Y) ^ 2 ∂σ) +
      2 * Y * ⟪ψ, harmonicProj 5 2 y⟫ := by
  intro Θ ψ Y
  have hp : ψ ∈ sphericalHarmonic 5 2 := harmonicProj_mem _ _ _
  have he : ⇑ψ =ᵐ[σ] Θ := (self_aw_two_isometry T hs ht).2
  have h₀ : (∫ η, Θ η ∂σ) = 0 := by
    let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕋 => (1 : ℝ))
    have hone : ⇑one =ᵐ[σ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
    have hm : one ∈ sphericalHarmonic 5 0 := by
      rw [sphericalHarmonic_zero_eq]
      exact Submodule.mem_span_singleton_self one
    have ho := (sphere_harmonicLadder (d := 5)
      (e := EuclideanSpace.single (0 : Fin 6) 1) (by simp)).orthogonal
    have hz : ⟪ψ, one⟫ = 0 := ho 2 0 (by decide) ψ hp one hm
    rw [inner_eq_integral_of_aeeq _ _ he hone] at hz
    simpa only [mul_one] using hz
  have hpair : ⟪ψ, harmonicProj 5 2 y⟫ = ∫ η, Θ η * y η ∂σ :=
    self_mode_matrix_test (T := T) (memLp_of_continuous_sphere hy) hp he
  have hΘ : Continuous Θ := continuous_const.mul (continuous_subtype_val.inner
    ((Matrix.toEuclideanLin T).continuous_of_finiteDimensional.comp continuous_subtype_val))
  have hi : Integrable (fun η => Θ η * (y η - Y) ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (hΘ.mul ((hy.sub continuous_const).pow 2))
  have hj : Integrable (fun η => 2 * Y * (Θ η * y η)) σ :=
    (integrable_sphere_of_continuous 5 _ (hΘ.mul hy)).const_mul (2 * Y)
  have hij : Integrable (fun η => Θ η * (y η - Y) ^ 2 + 2 * Y * (Θ η * y η)) σ :=
    hi.add hj
  have hk := (integrable_sphere_of_continuous 5 _ hΘ).const_mul (Y ^ 2)
  have h (η : 𝕋) : Θ η * y η ^ 2 =
      Θ η * (y η - Y) ^ 2 + 2 * Y * (Θ η * y η) - Y ^ 2 * Θ η := by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h), integral_sub hij hk,
    integral_add hi hj, integral_const_mul, integral_const_mul, h₀, mul_zero, sub_zero, hpair]

/-- The same splitting in the normalized direction, including the zero matrix. -/
theorem self_aw_three_slice_scaled (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    {y : 𝕋 → ℝ} (hy : Continuous y) (r : ℝ) :
    let Θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫
    let ψ := harmonicProj 5 2 Θ
    let Y := ∫ η, y η ∂σ
    let k := 54 * ‖T‖
    let θ := NormedSpace.normalize ψ
    54 * r * (∫ η, Θ η * y η ^ 2 ∂σ) = 54 * r * (∫ η, Θ η * (y η - Y) ^ 2 ∂σ) +
      2 * r * (k * Y * ⟪θ, harmonicProj 5 2 y⟫) := by
  intro Θ ψ Y k θ
  have hn : ‖ψ‖ = ‖T‖ := (self_aw_two_isometry T hs ht).1
  have h : ⟪ψ, harmonicProj 5 2 y⟫ = ‖T‖ * ⟪θ, harmonicProj 5 2 y⟫ := by
    rw [← hn, ← real_inner_smul_left, show ‖ψ‖ • θ = ψ from NormedSpace.norm_smul_normalize ψ]
  have he : (∫ η, Θ η * y η ^ 2 ∂σ) = (∫ η, Θ η * (y η - Y) ^ 2 ∂σ) +
      2 * Y * ⟪ψ, harmonicProj 5 2 y⟫ := self_aw_three_slice T hs ht hy
  rw [he, h]
  unfold k
  ring

end HarmonicMap
