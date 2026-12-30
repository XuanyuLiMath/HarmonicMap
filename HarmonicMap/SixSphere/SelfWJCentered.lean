module

public import HarmonicMap.SixSphere.SelfWJNormalize
public import HarmonicMap.SixSphere.SelfModeParseval
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.Ring

/-!
# Centering the angular multiplier of the spread matrix

III.4E.1 of `main.tex`. The normalized multiplier agrees with
the unnormalized term of (AX5) after subtracting the angular mean.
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

/-- Restore the coefficient of (AX5) in the pairing on the centered field. -/
theorem self_wj_centered (S T : 𝕄)
    (he : ∀ η : 𝕋, (54 * ‖S‖) * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ =
      54 * (Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S η⟫))
    {y : 𝕋 → ℝ} (hy : MemLp y 2 σ) (r : ℝ) :
    let Y := hy.toLp y - (sphericalHarmonic 5 0).starProjection (hy.toLp y)
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S η⟫
    let m := ∫ η, y η ∂σ
    r * (54 * ‖S‖ * (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * Y η * Y η ∂σ)) =
      54 * r * (∫ η, θ η * (y η - m) ^ 2 ∂σ) := by
  intro Y θ m
  have hp : (sphericalHarmonic 5 0).starProjection (hy.toLp y) = harmonicProj 5 0 y :=
    (harmonicProj_of_ae_eq hy.coeFn_toLp.symm).symm
  have hY : ⇑Y =ᵐ[σ] fun η => y η - m := by
    unfold Y
    rw [hp]
    filter_upwards [Lp.coeFn_sub (hy.toLp y) (harmonicProj 5 0 y), hy.coeFn_toLp,
      self_mode_mean hy] with η h h₁ h₂
    rw [h, Pi.sub_apply, h₁, h₂]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hY] with η h
  rw [h, ← mul_assoc (54 * ‖S‖), ← mul_assoc (54 * ‖S‖), he]
  unfold θ
  ring

end HarmonicMap
