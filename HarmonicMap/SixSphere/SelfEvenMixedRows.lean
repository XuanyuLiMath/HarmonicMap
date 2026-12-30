module

public import HarmonicMap.SixSphere.SelfEvenMixedMass
public import HarmonicMap.Defs.SelfRE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted mixed rows of the angular-linear quadratic

III.3C.3, `main.tex` lines 12527–12580. The mixed entries occur in
two symmetric positions. Averaging their row weights gives the base
coefficient of each column in (RE9).
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- A mixed column receives the average of the two participating row weights. -/
theorem self_even_mixed_rows (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 2)
    (hm : ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e φ i j = 0)
    (c : Fin 7 → ℝ) :
    let T := selfEvenEntry e φ
    let N := fun i : Fin 6 => 2 * T i.castSucc (Fin.last 6) ^ 2
    (∑ i, c i * ∑ j, T i j ^ 2) = ∑ i : Fin 6, ((c i.castSucc + c (Fin.last 6)) / 2) * N i := by
  intro T N
  have hz (i j : Fin 6) : T i.castSucc j.castSucc = 0 :=
    hm _ _ (by simp only [Fin.castSucc_ne_last])
  have hs (i : Fin 6) : T (Fin.last 6) i.castSucc = T i.castSucc (Fin.last 6) :=
    self_even_entry_symm e φ _ _
  have ht : T (Fin.last 6) (Fin.last 6) = 0 := by
    have h : ∑ i, T i i = 0 := self_even_entry_trace e hφ
    simpa only [Fin.sum_univ_castSucc (n := 6), hz, sum_const_zero, zero_add] using h
  simp only [Fin.sum_univ_castSucc (n := 6), hz, hs, ht, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero, zero_add, add_zero, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold N
  ring

/-- The base coefficient in (RE9) before subtracting the fourth projection cost. -/
theorem self_even_mixed_base (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 2)
    (hm : ∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e φ i j = 0)
    (x : Fin 7 → ℝ) :
    let ℓ := x (Fin.last 6)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let T := selfEvenEntry e φ
    let N := fun i : Fin 6 => 2 * T i.castSucc (Fin.last 6) ^ 2
    9.8563 * ‖φ‖ ^ 2 + 14.295 * (∑ i, x i * ∑ j, T i j ^ 2) -
      4 / 11 * (∑ i, selfREWeight δ i * ∑ j, T i j ^ 2) =
      ∑ i : Fin 6, (9.8563 + 14.295 * ((7 - ℓ) / 6 + ℓ + δ i) / 2 -
        276 / 77 * (5 / 12) + 36 / 11 * δ i) * N i := by
  intro ℓ δ T N
  have hn : ‖φ‖ ^ 2 = ∑ i, N i := by
    unfold N
    rw [← mul_sum]
    exact (self_even_mixed_mass e hφ).2 hm
  unfold T
  rw [hn, self_even_mixed_rows e hφ hm x, self_even_mixed_rows e hφ hm (selfREWeight δ)]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [selfREWeight, Fin.lastCases_castSucc, Fin.lastCases_last, δ, ℓ, N, T]
  ring

end HarmonicMap
