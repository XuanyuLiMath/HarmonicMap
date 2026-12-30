module

public import HarmonicMap.Defs.SixSphere
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Centered row differences on the first six axes

III.3A, `main.tex` lines 11794–11807 and 11980–11995. The centered
second moment gives both the exact row sum of squared differences
and a uniform bound for each squared difference.
-/

open Finset

public section

namespace HarmonicMap

/-- The strong-axis deviations and the squared differences used in (RE). -/
theorem self_re_spread {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    (∑ i, δ i) = 0 ∧ (∑ i, δ i ^ 2) = 7 * v ∧
      (∀ i, δ i ^ 2 ≤ 35 * v / 6) ∧ (∀ i, |δ i| < 0.587) ∧
      (∀ i, ∑ k, (δ i - δ k) ^ 2 = 6 * δ i ^ 2 + 7 * v) ∧
      (∀ i k, (δ i - δ k) ^ 2 ≤ 14 * v) := by
  intro ℓ v δ
  have hδ : ∑ i, δ i = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    simp only [δ, ℓ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hs]
  have hv : ∑ i, δ i ^ 2 = 7 * v := (self_ea_split hs (hl.trans (by norm_num))).1
  have hb := (self_g_eight_moments hδ hv).2.2
  refine ⟨hδ, hv, hb, fun i => ?_, fun i => ?_, fun i k => ?_⟩
  · change v < 0.059 at hv'
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    linarith only [hb i, hv']
  · simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hδ, hv, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_zero, sub_zero]
  · by_cases h : i = k
    · subst k
      linarith only [hb i, sq_nonneg (δ i)]
    have hp : δ i ^ 2 + δ k ^ 2 ≤ ∑ l, δ l ^ 2 := by
      rw [← add_sum_erase univ _ (mem_univ i)]
      exact add_le_add le_rfl (single_le_sum (fun l _ => sq_nonneg (δ l))
        (mem_erase.mpr ⟨Ne.symm h, mem_univ k⟩))
    linarith only [hp, hv, sq_nonneg (δ i + δ k)]

end HarmonicMap
