module

public import HarmonicMap.SixSphere.SelfMultiplierLinear
import HarmonicMap.SixSphere.SelfMultiplierPair
import HarmonicMap.SixSphere.SelfMultiplierUp
import HarmonicMap.SixSphere.SelfModeLinear
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Upward estimate for the quadratic multiplier

III.2C.2, `main.tex` lines 11285–11309. Apply the double raising
bound to the two projections in the pairing. At degree one the
linear representation gives a sharper factor.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Upward pairing in the exceptional case of a linear input. -/
theorem self_multiplier_one (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    (hn : ‖T‖ ^ 2 = 24) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 1) (hψ : ψ ∈ sphericalHarmonic 5 3) :
    |∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ| ≤
      Real.sqrt 1.35 * ‖φ‖ * ‖ψ‖ := by
  obtain ⟨a, ha, hna⟩ := self_mode_linear hφ
  let θ := harmonicProj 5 2 (fun η : 𝕋 => ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫)
  have hd : ‖dirStep 5 3 a θ‖ ≤ Real.sqrt 1.35 * ‖φ‖ := by
    have hr : 6 * ‖dirStep 5 3 a θ‖ ^ 2 ≤ 1.35 * ‖a‖ ^ 2 :=
      (self_multiplier_linear T hs ht hn a).2.2
    rw [hna] at hr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [hr]
  have hp : ⟪dirStep 5 3 a θ, ψ⟫ =
      ∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ := by
    rw [inner_dirStep_left 3 a θ hψ, ← sphereMul_symm]
    refine inner_eq_integral_of_aeeq _ _ ?_ Filter.EventuallyEq.rfl
    filter_upwards [coeFn_sphereMul 5 a θ, (self_multiplier_projection T hs ht).1, ha]
      with η h₁ h₂ h₃
    rw [h₁, h₂, h₃, mul_comm]
  rw [← hp]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

/-- The general upper bound for the jump by two degrees in (2C.3). -/
theorem self_multiplier_jump (T : 𝕄) (hn : ‖T‖ ^ 2 = 24) (i : ℕ) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) (hψ : ψ ∈ sphericalHarmonic 5 (i + 2)) :
    |∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ| ≤
      Real.sqrt (24 * ((i : ℝ) + 1) * (i + 2) / ((2 * (i : ℝ) + 6) * (2 * i + 8))) *
        ‖φ‖ * ‖ψ‖ := by
  have he : (∑ a, ∑ b, T a b ^ 2) = 24 := by
    rw [← hn, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact (Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).symm
  rw [self_multiplier_pair T i hφ hψ]
  exact self_multiplier_up T he i hφ hψ

end HarmonicMap
