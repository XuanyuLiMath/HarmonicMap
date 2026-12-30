module

public import HarmonicMap.SixSphere.SelfFIRatio
public import HarmonicMap.SixSphere.SelfRESpreadCenter
import HarmonicMap.SixSphere.SelfG8Moments
import HarmonicMap.SixSphere.SelfG19Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size of the trace-free first harmonic

III.3E.3, `main.tex` lines 13279–13307. The lower bound in the
comparison of centered norms gives the operator bound on the diagonal
and, via the fourth moment estimate, the norm of its centered square.
-/

open Finset

public section

namespace HarmonicMap

/-- The three diagonal estimates of (M.6), also valid at zero spread. -/
theorem self_moment_six_diagonal (α a δ : Fin 6 → ℝ) {s ℓ v : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv : 0 ≤ v) (hδ : ∑ i, δ i = 0) (hd : ∑ i, δ i ^ 2 = 7 * v)
    (ha : ∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i) (hα : ∀ i, α i = Real.sqrt s * a i)
    (hn : ∑ i, (a i - (∑ j, a j) / 6) ^ 2 ≤ 0.1255) :
    let ρ := (∑ i, α i) / 6
    let M := fun i => α i - ρ
    let N := ∑ i, M i ^ 2
    (∑ i, M i) = 0 ∧ 1.86 ^ 2 * N ≤ 7 * v ∧
      (∀ i, |M i| ≤ 1.30 * Real.sqrt v) ∧
      (∑ i, (M i ^ 2 - N / 6) ^ 2) ≤ (1.51 * v) ^ 2 := by
  intro ρ M N
  let t := fun i => a i - (∑ j, a j) / 6
  let n := ∑ i, t i ^ 2
  have hn₀ : 0 ≤ n := sum_nonneg fun _ _ => sq_nonneg _
  have hM : ∑ i, M i = 0 := by
    simp only [M, ρ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hN : N = s * n := by
    have he (i) : M i = Real.sqrt s * t i := by
      simp only [M, ρ, t, hα, ← mul_sum]
      ring
    simp only [N, he, mul_pow, Real.sq_sqrt hs, ← mul_sum, n]
  have hN' : 1.86 ^ 2 * N ≤ 7 * v := by
    obtain ⟨ht, hS, he⟩ := self_re_spread_center a δ hδ ha
    have h := (self_fi_ratio t δ ht (rfl : ∑ i, t i ^ 2 = n) hd hS he hl hl' hn).1
    have h₂ := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt hn₀, Real.sq_sqrt (by positivity)] at h₂
    exact (mul_le_mul_of_nonneg_left (hN.trans_le
      (mul_le_of_le_one_left hn₀ hs')) (sq_nonneg _)).trans h₂
  refine ⟨hM, hN', fun i => ?_, ?_⟩
  · have hi : M i ^ 2 ≤ 35 * (N / 7) / 6 :=
      (self_g_eight_moments hM (show ∑ i, M i ^ 2 = 7 * (N / 7) by unfold N; ring)).2.2 i
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt hv]
    linarith only [hi, hN', hv]
  · have h := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (hN.symm ▸ mul_nonneg hs hn₀)) hN' 2
    have hf : ∑ i, (M i ^ 2 - N / 6) ^ 2 ≤ 5 / 9 * N ^ 2 := self_g_nineteen_fourth hM
    linarith only [h, hf, sq_nonneg v]

end HarmonicMap
