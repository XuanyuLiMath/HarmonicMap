module

public import HarmonicMap.Defs.CurrentOperator
import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.LinearAlgebra.TangentialMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The upward quadratic multiplier bound

III.2C.2, (2C.3), `main.tex` lines 11285–11309. Transfer both projected
coordinate multiplications to the test harmonic of degree i + 2. The two
lowering norm identities then give the general upward constant.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem multiplier_step_dual {i j : ℕ} (a : Fin 6) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) (hψ : ψ ∈ sphericalHarmonic 5 j) :
    ⟪degreeStep 5 j a φ, ψ⟫ = ⟪φ, degreeStep 5 i a ψ⟫ := by
  rw [inner_degreeStep_left a φ hψ, real_inner_comm (degreeStep 5 i a ψ) φ,
    inner_degreeStep_left a ψ hφ, ← sphereMul_symm, real_inner_comm]

private theorem multiplier_step_norm (i : ℕ) {ψ : 𝓛}
    (hψ : ψ ∈ sphericalHarmonic 5 (i + 1)) :
    (∑ a, ‖degreeStep 5 i a ψ‖ ^ 2) = ((i : ℝ) + 1) / (2 * i + 6) * ‖ψ‖ ^ 2 := by
  have h := (sum_normSq_degreeStep i hψ).1
  push_cast at h
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith only [h]

/-- General upward entry in (2C.3), in dual form. Only the squared Frobenius
norm of the matrix is required for this bound. -/
theorem self_multiplier_up (T : Matrix (Fin 6) (Fin 6) ℝ)
    (ht : (∑ a, ∑ b, T a b ^ 2) = 24) (i : ℕ) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) (hψ : ψ ∈ sphericalHarmonic 5 (i + 2)) :
    |∑ a, ∑ b, T a b * ⟪degreeStep 5 (i + 2) a (degreeStep 5 (i + 1) b φ), ψ⟫| ≤
      Real.sqrt (24 * ((i : ℝ) + 1) * (i + 2) / ((2 * (i : ℝ) + 6) * (2 * i + 8))) *
        ‖φ‖ * ‖ψ‖ := by
  let D := fun (a b : Fin 6) => degreeStep 5 i b (degreeStep 5 (i + 1) a ψ)
  have he (a b : Fin 6) :
      ⟪degreeStep 5 (i + 2) a (degreeStep 5 (i + 1) b φ), ψ⟫ = ⟪φ, D a b⟫ := by
    rw [multiplier_step_dual a (degreeStep_mem (i + 1) b φ) hψ]
    exact multiplier_step_dual b hφ (degreeStep_mem (i + 1) a ψ)
  have hd (a : Fin 6) : (∑ b, ‖D a b‖ ^ 2) =
      ((i : ℝ) + 1) / (2 * i + 6) * ‖degreeStep 5 (i + 1) a ψ‖ ^ 2 :=
    multiplier_step_norm i (degreeStep_mem (i + 1) a ψ)
  have hp : (∑ a, ∑ b, ⟪φ, D a b⟫ ^ 2) ≤ ‖φ‖ ^ 2 * ∑ a, ∑ b, ‖D a b‖ ^ 2 := by
    simp only [mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  simp_rw [he]
  refine (double_cauchy_schwarz T (fun a b => ⟪φ, D a b⟫)).trans ?_
  rw [ht]
  refine (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 24)).trans ?_
  simp_rw [hd]
  rw [← mul_sum, multiplier_step_norm (i + 1) hψ]
  push_cast
  apply le_of_eq
  field_simp
  ring

end HarmonicMap
