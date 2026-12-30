module

public import HarmonicMap.SixSphere.SelfEvenEntryMass
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Mass in the angular-linear entries of a quadratic

III.3C.3, `main.tex` lines 12527–12580. Each mixed entry occurs in
both the last row and the last column. This gives the factor of two
in the squared mass and in the bound for the middle projection.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Twice the last-column mixed mass is the full mass for an angular-linear quadratic. -/
theorem self_even_mixed_mass (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) :
    let T := selfEvenEntry e φ
    let N := ∑ j : Fin 6, T j.castSucc (Fin.last 6) ^ 2
    2 * N ≤ ‖φ‖ ^ 2 ∧
      ((∀ i j : Fin 7, (i = Fin.last 6 ↔ j = Fin.last 6) → T i j = 0) →
        ‖φ‖ ^ 2 = 2 * N) := by
  intro T N
  let R := ∑ i : Fin 6, ∑ j : Fin 6, T i.castSucc j.castSucc ^ 2
  have hs (j : Fin 6) : T (Fin.last 6) j.castSucc = T j.castSucc (Fin.last 6) :=
    self_even_entry_symm e φ _ _
  have he : ‖φ‖ ^ 2 = R + N + (N + T (Fin.last 6) (Fin.last 6) ^ 2) := by
    have hm : ‖φ‖ ^ 2 = ∑ i, ∑ j, T i j ^ 2 := (self_even_entry_mass e hφ).symm
    simp only [Fin.sum_univ_castSucc (n := 6), sum_add_distrib, hs] at hm
    exact hm
  constructor
  · have hr : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    linarith only [he, hr, sq_nonneg (T (Fin.last 6) (Fin.last 6))]
  · intro h
    have hz (i j : Fin 6) : T i.castSucc j.castSucc = 0 :=
      h _ _ (by simp only [Fin.castSucc_ne_last])
    have hr : R = 0 := by simp [R, hz]
    rw [he, hr, h _ _ Iff.rfl, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, two_mul]

/-- A mixed-entry pairing controls the projection mass by Cauchy–Schwarz. -/
theorem self_even_mixed_bound (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (a : Fin 6 → ℝ)
    (h : ‖φ‖ ^ 2 = 2 / 11 * ∑ j : Fin 6, a j * selfEvenEntry e φ j.castSucc (Fin.last 6)) :
    ‖φ‖ ^ 2 ≤ 2 / 121 * ∑ j, a j ^ 2 := by
  have ha : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hp : 0 < ‖φ‖ ^ 2
  · apply le_of_mul_le_mul_right _ hp
    have hm := mul_le_mul_of_nonneg_left (self_even_mixed_mass e hφ).1 ha
    have hc := sum_mul_sq_le_sq_mul_sq univ a
      (fun j : Fin 6 => selfEvenEntry e φ j.castSucc (Fin.last 6))
    have he := congrArg (fun x : ℝ => x ^ 2) h
    linarith only [he, hc, hm]
  · linarith only [hp, ha]

end HarmonicMap
