module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centering the diagonal of the strong cubic

III.3E.3, `main.tex` lines 13223–13260. The angular-one coordinates
multiply √6 times the angular variable. With this normalization the
shift in (M.4) splits into its mean and a trace-free diagonal.
-/

open Finset

public section

namespace HarmonicMap

private theorem moment_four_axis_factor {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (16 * s / 6237) * (99 / 128) * Real.sqrt 6 =
      Real.sqrt s / (84 * Real.sqrt (32 / 2079)) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, div_pow, Real.sq_sqrt hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079),
    Real.sq_sqrt (by positivity : 0 ≤ 16 * s / 6237)]
  ring

/-- The shift from the first cubic square in the coordinates of (M.4). -/
theorem self_moment_four_axis (α a C : Fin 6 → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (ha : ∀ i, α i = Real.sqrt s * a i) :
    let σ := Real.sqrt (32 / 2079)
    let c := Real.sqrt (16 * s / 6237)
    let ρ := (∑ i, α i) / 6
    let H := (∑ i, C i) / Real.sqrt 6
    let o := ρ / (84 * σ) - H / 23.36
    let B := fun i => (α i - ρ) / (84 * σ) - Real.sqrt 6 * (C i - (∑ j, C j) / 6) / 23.36
    (∑ i, B i) = 0 ∧ ∀ i, c * (99 / 128) * a i - C i / 23.36 = (o + B i) / Real.sqrt 6 := by
  intro σ c ρ H o B
  constructor
  · simp only [B, ρ, sum_sub_distrib, ← sum_div, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hH : H = Real.sqrt 6 * (∑ i, C i) / 6 := by
    unfold H
    rw [div_eq_iff (by positivity), div_mul_eq_mul_div, mul_right_comm, ← sq,
      Real.sq_sqrt (by norm_num)]
    ring
  have hc : c * (99 / 128) * Real.sqrt 6 = Real.sqrt s / (84 * σ) :=
    moment_four_axis_factor hs
  intro i
  unfold o B
  rw [eq_div_iff (by positivity), sub_mul, mul_right_comm (c * _) (a i), hc, hH, ha i]
  ring

end HarmonicMap
