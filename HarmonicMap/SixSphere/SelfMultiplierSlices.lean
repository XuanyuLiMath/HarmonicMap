module

public import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.LinearCombination

/-!
# Angular slice fractions from directional projections

III.2C.2, `main.tex` lines 11309–11319. The normalized squared norms of the
lower steps give the slice fractions. Orthogonality and the ladder identity
then give the second moment of each coordinate.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Each nonzero harmonic of positive degree has normalized nonnegative slice fractions. -/
theorem self_multiplier_fractions (e : OrthonormalBasis (Fin 6) ℝ 𝔽) (i : ℕ)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) (hne : φ ≠ 0) :
    let n : ℝ := (i : ℝ) + 1
    let ρ := fun k => (2 * n + 4) * ‖dirStep 5 i (e k) φ‖ ^ 2 / (n * ‖φ‖ ^ 2)
    (∀ k, 0 ≤ ρ k) ∧ (∑ k, ρ k) = 1 ∧ ∀ k, ‖sphereMul 5 (e k) φ‖ ^ 2 =
      ((1 + 2 * n * ρ k) / (2 * n + 6)) * ‖φ‖ ^ 2 := by
  intro n ρ
  have hn : 0 < n := by unfold n; positivity
  have hnorm := norm_pos_iff.mpr hne
  have hd : n * ‖φ‖ ^ 2 ≠ 0 := by positivity
  refine ⟨fun k => by unfold ρ; positivity, ?_, fun k => ?_⟩
  · have hs := (sum_normSq_dirStep e i hφ).1
    unfold ρ
    rw [← Finset.sum_div, ← Finset.mul_sum, div_eq_iff hd, one_mul]
    unfold n
    push_cast at hs
    linear_combination hs
  · have he : ρ k * (n * ‖φ‖ ^ 2) = (2 * n + 4) * ‖dirStep 5 i (e k) φ‖ ^ 2 :=
      div_mul_cancel₀ _ hd
    have hu := (sphereMul_eq_dirStep_add (e k) hφ).2
    simp only [e.norm_eq_one, one_pow, one_mul, Nat.cast_ofNat] at hu
    have hp := inner_sphereMul_dirStep (e k) (e k) hφ hφ
    simp only [real_inner_self_eq_norm_sq] at hp
    rw [hp, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    unfold n at he ⊢
    linear_combination hu - 2 * he

end HarmonicMap
