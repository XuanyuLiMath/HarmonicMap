module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided bounds for the centered diagonal

III.7D.3 of `main.tex`. The lower endpoint follows from the trace-free
second moment. The upper endpoint uses nonnegativity before centering.
-/

open Finset

public section

namespace HarmonicMap

/-- The coordinate interval for the trace-free correction in (FI24). -/
theorem self_oa_center (F B : Fin 6 → ℝ) {p s d : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hb : ∀ i, 0 ≤ B i) (hm : (∑ i, B i) ≤ 5.29 * p ^ 2)
    (hf : ∀ i, F i = -(8 / Real.sqrt 6237 * Real.sqrt s) * B i + d)
    (hz : (∑ i, (F i - (∑ j, F j) / 6) ^ 2) ≤ (0.44 * p ^ 2) ^ 2) :
    ∀ i, F i - (∑ j, F j) / 6 ∈ Set.Icc (-(0.402 * p ^ 2)) (0.095 * p ^ 2) := by
  let E := fun i => F i - (∑ j, F j) / 6
  have hE : ∑ i, E i = 0 := by
    simp only [E, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hsq := (self_g_eight_moments hE
    (show ∑ i, E i ^ 2 = 7 * ((∑ i, E i ^ 2) / 7) by ring)).2.2
  change (∑ i, E i ^ 2) ≤ (0.44 * p ^ 2) ^ 2 at hz
  intro i
  constructor
  · change -(0.402 * p ^ 2) ≤ E i
    have hi : |E i| ≤ 0.402 * p ^ 2 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      linarith only [hsq i, hz, sq_nonneg (p ^ 2)]
    exact (abs_le.mp hi).1
  · let c := 8 / Real.sqrt 6237 * Real.sqrt s
    have hc : 0 ≤ c := by unfold c; positivity
    have hc' : c ≤ 0.105 := by
      have hr : Real.sqrt s ≤ 1 := by
        rw [← sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one, Real.sq_sqrt hs, one_pow]
        exact hs'
      have hl : 78 ≤ Real.sqrt 6237 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      refine (mul_le_of_le_one_right (by positivity : 0 ≤ 8 / Real.sqrt 6237) hr).trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith only [hl]
    change ∀ i, F i = -c * B i + d at hf
    have hsum : (∑ j, F j) = -c * (∑ j, B j) + 6 * d := by
      simp only [hf, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
    rw [hsum, hf i]
    linarith only [mul_nonneg hc (hb i), mul_le_mul_of_nonneg_left hm hc,
      mul_le_mul_of_nonneg_right hc' (sq_nonneg p), sq_nonneg p]

end HarmonicMap
