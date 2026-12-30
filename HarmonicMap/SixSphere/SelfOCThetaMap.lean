module

public import HarmonicMap.Defs.SelfAK
import HarmonicMap.SixSphere.SelfAWTwoAxis
import HarmonicMap.Sphere.DirStep
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The quadratic multiplier on angular constants

III.5D.3 of `main.tex`. Multiplying a constant vector by the normalized
quadratic places every component in degree two. The matrix isometry
determines the norm of this linear map.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem oc_theta_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : E) :
    ∃ N : 𝔽 →L[ℝ] PiLp 2 (fun _ : Fin 6 => E), ∀ F : 𝔽,
      ‖N F‖ = ‖θ‖ * ‖F‖ ∧ ∀ i, N F i = (F i : ℝ) • θ := by
  let L : 𝔽 →ₗ[ℝ] PiLp 2 (fun _ : Fin 6 => E) :=
    { toFun := fun F => WithLp.toLp 2 (fun i => (F i : ℝ) • θ)
      map_add' := fun F G => PiLp.ext fun i => add_smul (F i) (G i) θ
      map_smul' := fun c F => PiLp.ext fun i => mul_smul c (F i) θ }
  refine ⟨L.toContinuousLinearMap, fun F => ⟨?_, fun _ => rfl⟩⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2 _ F, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(F i : ℝ) • θ‖ ^ 2 = ‖θ‖ ^ 2 * ‖F i‖ ^ 2
  rw [norm_smul, mul_pow, mul_comm]

/-- The degree-two map retains the full multiplier bound of (OC2). -/
theorem self_oc_theta_map (K : 𝕄) (hs : Kᵀ = K) (ht : K.trace = 0)
    {p : ℝ} (hk : ‖K‖ ≤ 7.114 * p) :
    ∃ N : 𝔽 →L[ℝ] PiLp 2 (fun _ : Fin 6 => ↥(sphericalHarmonic 5 2)),
      ∀ F : 𝔽, ‖N F‖ ≤ 7.114 * p * ‖F‖ ∧
      ∀ i, ⇑(↑(N F i) : 𝓛) =ᵐ[σ] fun η : 𝕋 => selfAKTheta K η * F i := by
  let φ := harmonicProj 5 2 (fun η : 𝕋 => selfAKTheta K η)
  let θ : ↥(sphericalHarmonic 5 2) := ⟨φ, harmonicProj_mem _ _ _⟩
  have hn : ‖θ‖ = ‖K‖ := (self_aw_two_isometry K hs ht).1
  have he : ⇑φ =ᵐ[σ] fun η => selfAKTheta K η := (self_aw_two_isometry K hs ht).2
  obtain ⟨N, hN⟩ := oc_theta_linear θ
  refine ⟨N, fun F => ⟨?_, fun i => ?_⟩⟩
  · rw [(hN F).1, hn]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg F)
  · rw [(hN F).2 i]
    change ⇑((F i : ℝ) • φ) =ᵐ[σ] _
    filter_upwards [Lp.coeFn_smul (F i) φ, he] with η h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, mul_comm]

end HarmonicMap
