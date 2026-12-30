module

public import HarmonicMap.SixSphere.SelfZonalTail
public import HarmonicMap.Defs.SelfLK
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The weighted derivative on the two low modes

III.6B.2 of `main.tex`. The change to the second row has a mixed
term with degree four. The fourth row couples to degree six as well.
All subsequent rows agree term by term.
-/

public section

namespace HarmonicMap

private theorem lk_first_rows {F H : ℕ → ℝ} (hz : H 2 = 0)
    (he : ∀ j, 4 ≤ j → H j = F j) (hf : ∀ j, Odd j → F j = 0) (hh : ∀ j, Odd j → H j = 0) :
    let R := fun (G : ℕ → ℝ) (j : ℕ) => selfZonalRow G (j + 1) ^ 2 / (((j : ℝ) + 1) * (j + 6))
    let n := F 2
    let x := F 4
    let y := F 6
    let T := selfZonalT 2
    let U := selfZonalU 2
    (∑ i ∈ Finset.range 4, R F i) - (∑ i ∈ Finset.range 4, R H i) =
      (T ^ 2 / 14 + U ^ 2 / 36) * n ^ 2 +
      2 * n * (-U * (T / 14 + selfZonalT 4 / 36) * x + U * selfZonalU 4 / 36 * y) := by
  intro R n x y T U
  have h₀ : selfZonalU 0 = 0 := by simp [selfZonalU]
  have h₁ : R F 0 = R H 0 := by
    norm_num [R, selfZonalRow, hf 1 (by decide), hh 1 (by decide), hf 3 (by decide),
      hh 3 (by decide), h₀]
  have h₃ : R F 2 = R H 2 := by
    norm_num [R, selfZonalRow, hf 1 (by decide), hh 1 (by decide), hf 3 (by decide),
      hh 3 (by decide), hf 5 (by decide), hh 5 (by decide)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₁, h₃]
  have h₂ : R F 1 - R H 1 =
      ((T * n - U * x) ^ 2 - (-U * x) ^ 2) / 14 := by
    norm_num [R, selfZonalRow, h₀, he 4 le_rfl, hz, T, U, n, x]
    ring
  have h₄ : R F 3 - R H 3 =
      ((selfZonalT 4 * x - U * n - selfZonalU 4 * y) ^ 2 -
      (selfZonalT 4 * x - selfZonalU 4 * y) ^ 2) / 36 := by
    norm_num [R, selfZonalRow, he 4 le_rfl, he 6 (by decide), hz, U, n, x, y]
    ring
  linarith only [h₂, h₄]

/-- The exact low and mixed entries for the derivative weighted by the squared radius. -/
theorem self_lk_row {F H : ℕ → ℝ} (hz : H 2 = 0)
    (he : ∀ j, 4 ≤ j → H j = F j) (hf : ∀ j, Odd j → F j = 0) (hh : ∀ j, Odd j → H j = 0)
    {A B : ℝ}
    (hA : HasSum (fun j => selfZonalRow F (j + 1) ^ 2 / (((j : ℝ) + 1) * (j + 6))) A)
    (hB : HasSum (fun j => selfZonalRow H (j + 1) ^ 2 / (((j : ℝ) + 1) * (j + 6))) B) :
    let n := F 2
    let x := F 4
    let y := F 6
    (selfZonalT 2 ^ 2 / 14 + selfZonalU 2 ^ 2 / 36) * n ^ 2 +
      2 * n * (-selfZonalU 2 * (selfZonalT 2 / 14 + selfZonalT 4 / 36) * x +
        selfZonalU 2 * selfZonalU 4 / 36 * y) = A - B := by
  intro n x y
  have h := (hasSum_nat_add_iff' 4).mpr hA
  have k := (hasSum_nat_add_iff' 4).mpr hB
  have h' : ∀ j, 3 ≤ j → H j = F j := by
    intro j hj
    by_cases ht : j = 3
    · subst j
      rw [hh 3 (by decide), hf 3 (by decide)]
    · exact he j (by omega)
  rw [← lk_first_rows hz he hf hh]
  suffices h₀ : A - (∑ j ∈ Finset.range 4, selfZonalRow F (j + 1) ^ 2 /
      (((j : ℝ) + 1) * (j + 6))) = B - (∑ j ∈ Finset.range 4, selfZonalRow H (j + 1) ^ 2 /
      (((j : ℝ) + 1) * (j + 6))) by linarith only [h₀]
  refine h.unique (k.congr_fun fun j => ?_)
  dsimp only [selfZonalRow]
  rw [h' _ (by omega), h' _ (by omega), h' _ (by omega)]

end HarmonicMap
