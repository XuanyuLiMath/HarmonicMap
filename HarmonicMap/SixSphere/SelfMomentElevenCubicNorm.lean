module

public import HarmonicMap.SixSphere.SelfMomentElevenCubicRate
public import HarmonicMap.SixSphere.SelfMomentElevenMatrix
public import HarmonicMap.SixSphere.SelfMomentElevenTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Norm of the coefficient matrix on the strong cubic

III.3E.6, `main.tex` lines 13469–13486. Keep the contracted
moment norms separate in the two triangle inequalities.
-/

open Finset

public section

namespace HarmonicMap

/-- The scalar bound of (M.11) for the coefficient matrix of the cubic. -/
theorem self_moment_eleven_cubic_norm (b v : Fin 6 → ℝ)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let q := fun i => 8 * t i + 9 * d i
    let p := ∑ i, t i * b i
    let G := fun r i => (if r = i then -10 * p else 0) + 10 * t r * b i + b r * q i
    let c := 7 * Real.sqrt (32 / 2079) / 16 * Real.sqrt 6
    c * Real.sqrt (∑ r, ∑ i, G r i ^ 2) ≤ 0.367 := by
  intro t d q p G c
  let X := Real.sqrt (∑ i, b i ^ 2)
  let V := Real.sqrt (∑ i, v i ^ 2)
  let T := Real.sqrt (∑ i, t i ^ 2)
  let R := Real.sqrt (∑ i, q i ^ 2)
  have h (a : Fin 6 → ℝ) : Real.sqrt (∑ i, a i ^ 2) ^ 2 = ∑ i, a i ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hx : 12 * X ^ 2 + 168 * V ^ 2 = 1 := by unfold X V; rw [h, h, hn]
  have ht : T ≤ 0.6 * X + 8 * V :=
    self_moment_eleven_triangle b v (by norm_num) (by norm_num)
  have hr : R ≤ 0.3 * X + 64 * V := by
    have he : q = fun i => 0.3 * b i + 64 * v i := by
      funext i
      unfold q t d
      ring
    unfold R
    rw [he]
    exact self_moment_eleven_triangle b v (by norm_num) (by norm_num)
  have hc := self_moment_eleven_cubic_rate (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hx ht hr
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (show 0 ≤ c by unfold c; positivity)) hc
  have hg : (∑ r, ∑ i, G r i ^ 2) = 400 * p ^ 2 +
      100 * (∑ i, t i ^ 2) * (∑ i, b i ^ 2) + (∑ i, b i ^ 2) * (∑ i, q i ^ 2) :=
    self_moment_eleven_matrix b t q
  rw [hg]
  simp only [h]
  unfold p
  linarith only [sum_mul_sq_le_sq_mul_sq univ t b]

end HarmonicMap
