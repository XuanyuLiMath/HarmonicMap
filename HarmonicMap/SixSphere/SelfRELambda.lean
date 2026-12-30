module

public import HarmonicMap.SixSphere.SelfG19Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The projected spread in the angular cubic

III.3A.2, `main.tex` lines 12069–12091. Completing the square along
the centered singular values identifies Λₐ. The centered fourth moment
then bounds the part orthogonal to that direction.
-/

open Finset

public section

namespace HarmonicMap

/-- The identities for the six centered amplitudes and the bound for Λₐ. -/
theorem self_re_lambda (a δ : Fin 6 → ℝ) {y v : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = y + δ i) (hv₀ : 0 < v)
    (hS : 0 < ∑ i, a i) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let t := fun i => a i - S / 6
    let n := ∑ i, t i ^ 2
    let L := 36 * y - S ^ 2 - 6 * T ^ 2 / (7 * v)
    S ^ 2 = 36 * y - 6 * n ∧
    (∀ i, δ i = (S / 3) * t i + t i ^ 2 - n / 6) ∧
    L = 6 * ∑ i, (t i - (T / (7 * v)) * δ i) ^ 2 ∧
    L ≤ 5 / (6 * (S / 6) ^ 2) * n ^ 2 := by
  intro S T t n L
  have ht : ∑ i, t i = 0 := by
    simp only [t, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, S]
    ring
  have hs : S ^ 2 = 36 * y - 6 * n := by
    have he (i) : t i ^ 2 = y + δ i - S / 3 * a i + S ^ 2 / 36 := by
      unfold t
      linarith only [ha i]
    simp only [n, he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hδ, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, S]
    ring
  have hd (i) : δ i = S / 3 * t i + t i ^ 2 - n / 6 := by
    unfold t
    linarith only [ha i, hs]
  have hT : ∑ i, t i * δ i = T := by
    simp only [t, sub_mul, sum_sub_distrib, ← mul_sum, hδ, mul_zero, sub_zero, T]
  have hproj (A B : ℝ) : ∑ i, (A * t i - B * δ i) ^ 2 =
      A ^ 2 * L / 6 + 7 * v * (B - A * (T / (7 * v))) ^ 2 := by
    have he (i) : (A * t i - B * δ i) ^ 2 =
        A ^ 2 * t i ^ 2 - (2 * A * B) * (t i * δ i) + B ^ 2 * δ i ^ 2 := by ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hT, hv]
    unfold L
    rw [hs]
    unfold n
    field_simp
    ring
  refine ⟨hs, hd, ?_, ?_⟩
  · have h := hproj 1 (T / (7 * v))
    simp only [one_mul, sub_self, one_pow, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero] at h
    linarith only [h]
  · have hc : ∑ i, (t i ^ 2 - n / 6) ^ 2 ≤ 5 / 9 * n ^ 2 :=
      self_g_nineteen_fourth ht
    have he (i) : (t i ^ 2 - n / 6) ^ 2 = (S / 3 * t i - 1 * δ i) ^ 2 := by
      rw [hd i]
      ring
    simp_rw [he] at hc
    rw [hproj] at hc
    have hp : 0 ≤ 7 * v * (1 - S / 3 * (T / (7 * v))) ^ 2 := by positivity
    have hs₀ : 0 < S := hS
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hc, hp]

end HarmonicMap
