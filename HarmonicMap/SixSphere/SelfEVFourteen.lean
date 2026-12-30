module

public import HarmonicMap.SixSphere.SelfEVFourteenScalar
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# The weak mean term paired with the strong moments

III.6A.2 of `main.tex`. Sum the same scalar bound on all six
coordinates. The weak moments are signed throughout.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- (EV14) in the coordinates of the scalar term of (4G.2). -/
theorem self_ev_fourteen (B μ : ℝ) (b v : 𝔽) :
    let V := μ + 0.2 * B
    let R := (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let h := 0.69 * B - 3.5 * V
    let K := 0.45 * B + 1.5 * V
    let Uv := h * μ + K * B / 14
    let Ub := (21 / 8 * h * B + K * (μ + B)) / 14 - Uv / 5
    let Q := 0.30 * B ^ 2 - 1.14 * B * V + 1.65 * V ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    62.5 * ⟪Ub • b + Uv • v, j⟫ ≤ 0.50 * R * ‖j‖ ^ 2 + g * Q := by
  intro V R h K Uv Ub Q j g
  have hs (i : Fin 6) : 62.5 * (Ub * b i + Uv * v i) * j i ≤
      0.50 * R * j i ^ 2 + (20 * b i ^ 2 + 280 * v i ^ 2) * Q := by
    have hi := self_ev_fourteen_scalar B V (b i) (v i)
    dsimp only at hi
    rw [show V - 0.2 * B = μ by unfold V; ring] at hi
    exact hi
  have hsum := sum_le_sum (s := univ) fun i _ => hs i
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  unfold g
  rw [real_inner_comm, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, mul_sum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    ← mul_assoc (62.5 : ℝ)]
  exact hsum

end HarmonicMap
