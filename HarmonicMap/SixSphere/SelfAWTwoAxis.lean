module

public import HarmonicMap.SixSphere.SelfModeMatrix
import HarmonicMap.Sphere.DirStep
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The quadratic axis of the degree-two interaction

III.2B.3 and III.4C.3, `main.tex` lines 11160–11165 and 14808–14818.
The matrix isometry identifies the projected quadratic on the angular
five-sphere. Normalizing its L² class gives the direction in the
contraction, with the zero class allowed at zero spread.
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

/-- Projecting the normalized quadratic of a symmetric trace-free matrix preserves its norm. -/
theorem self_aw_two_isometry (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let θ := harmonicProj 5 2 (fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫)
    ‖θ‖ = ‖T‖ ∧ (⇑θ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫) := by
  intro θ
  obtain ⟨φ, hp, he, hn⟩ := self_mode_matrix T hs ht
  have hθ : θ = φ := (harmonicProj_of_ae_eq he.symm).trans
    (Submodule.starProjection_eq_self_iff.mpr hp)
  rw [hθ]
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn, he⟩

/-- The quadratic contraction is the axis scaled by K₀/108, also when the matrix vanishes. -/
theorem self_aw_two_axis (S₀ : 𝕄) (hs : S₀ᵀ = S₀) (ht : S₀.trace = 0) :
    let k := 54 * ‖S₀‖
    ∃ θ : 𝓛, ‖θ‖ ≤ 1 ∧ (k / 108) • θ =
      harmonicProj 5 2 (fun η : 𝕋 => Real.sqrt 6 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫) := by
  intro k
  let ψ := harmonicProj 5 2 (fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫)
  have hp : ψ ∈ sphericalHarmonic 5 2 := harmonicProj_mem _ _ _
  have hn : ‖ψ‖ = ‖S₀‖ := (self_aw_two_isometry S₀ hs ht).1
  have hr : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have he : ⇑((1 / 2 : ℝ) • ψ) =ᵐ[σ] fun η =>
      Real.sqrt 6 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫ := by
    have hψ : ⇑ψ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫ :=
      (self_aw_two_isometry S₀ hs ht).2
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) ψ, hψ] with η h₁ h₂
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, hr]
    ring
  refine ⟨NormedSpace.normalize ψ, ?_, ?_⟩
  · by_cases hz : ψ = 0
    · simp [hz]
    · exact (NormedSpace.norm_normalize hz).le
  · have hk : k / 108 = 1 / 2 * ‖ψ‖ := by rw [hn]; unfold k; ring
    rw [hk, mul_smul, NormedSpace.norm_smul_normalize, harmonicProj_of_ae_eq he.symm,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ hp)]

end HarmonicMap
