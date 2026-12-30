module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficients and comparison value for the angular trial

III.2A.3, `main.tex` lines 10604–10668. The bounds for the affine
coefficients and the polynomial identities in the squared radius are
valid for every real x with s = 1 - x. The comparison uses the exact first
radial moment and the six-decimal lower bound on π.
-/

public section

namespace HarmonicMap

/-- Trial coefficient bounds and expansions after substituting the squared radius. -/
theorem self_trial_constants (x : ℝ) :
    let a : ℝ := 0.68
    let d : ℝ := 1.69
    let b₀ : ℝ := 0.10
    let m₀ : ℝ := 1.14
    let δ : ℝ := 9 / 4
    let s := 1 - x
    let k := 1 + b₀ * x
    let c := d ^ 2 / 11
    let σ₀ := 3 * c
    let C₀ := 4 * d ^ 2 - δ * a ^ 2 - c
    let A := 5 / 4 * C₀ + m₀ * (1 - 7 * x)
    let Bc := 3 / 4 * C₀ + δ * a ^ 2 - 2 * m₀
    let lam := 5.1 * k ^ 2 - 4.5 * a * k
    let J := s * (5.25 * k ^ 2 - 4 * b₀ * x * k + 4 * b₀ ^ 2 * x * s)
    let V := 5.1 * J
    6.3536 < Bc ∧ 0.7789 < σ₀ ∧ 5.815 + 7.98 * s < A ∧
      lam = 2.805 - 0.816 * s + 0.051 * s ^ 2 ∧
      V = 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3 := by
  intro a d b₀ m₀ δ s k c σ₀ C₀ A Bc lam J V
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Bc, C₀, c, d, δ, a, m₀]
  · norm_num [σ₀, c, d]
  · unfold A C₀ c d δ a m₀ s
    linarith only
  · unfold lam k b₀ a s
    ring
  · unfold V J k b₀ s
    ring

/-- Exact rational coefficients of the comparison value and its strict upper bound. -/
theorem self_trial_comparison :
    let a : ℝ := 0.68
    let d : ℝ := 1.69
    let b₀ : ℝ := 0.10
    let γ : ℝ := 0.10
    let M := 75 * Real.pi / 256
    let P := 12.5 * d ^ 2 + 13 - 2 * b₀ / 7 + 25 * b₀ ^ 2 / 21 +
      22.5 * a * (1 + b₀ / 7) + 225 / 16 * a ^ 2 +
      γ * (1 / 2 - 11 * b₀ / 21 + 5 * b₀ ^ 2 / 42)
    let C := -d * (27 * (1 + a) + 11 * b₀ / 8)
    let H := 12.5 * d ^ 2 - d * M * (27 * (1 + a) + 11 * b₀ / 8) +
      13 - 2 * b₀ / 7 + 25 * b₀ ^ 2 / 21 + 22.5 * a * (1 + b₀ / 7) +
      225 / 16 * a ^ 2 + γ * (1 / 2 - 11 * b₀ / 21 + 5 * b₀ ^ 2 / 42)
    P = 396203 / 5600 ∧ P < 70.75054 ∧ C = -76.890775 ∧ H = P + C * M ∧
      H = 396203 / 5600 - 9226893 / 409600 * Real.pi ∧ H < -0.0188 := by
  intro a d b₀ γ M P C H
  have hp : P = 396203 / 5600 := by norm_num [P, a, d, b₀, γ]
  have hc : C = -76.890775 := by norm_num [C, a, d, b₀]
  have hh : H = P + C * M := by unfold H P C; ring
  have he : H = 396203 / 5600 - 9226893 / 409600 * Real.pi := by
    rw [hh, hp, hc]
    unfold M
    ring
  refine ⟨hp, by rw [hp]; norm_num, hc, hh, he, ?_⟩
  rw [he]
  linarith only [Real.pi_gt_d6]

end HarmonicMap
