module

public import HarmonicMap.SixSphere.SelfHBColumnSum
public import HarmonicMap.SixSphere.SelfHBOnePrice
public import HarmonicMap.SixSphere.SelfHBTwoEvenPrice
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The even spectrum of a strong coordinate

III.5B.4 and III.6A.1 of `main.tex`. The even cubic column starts at
round degree four, whose eigenvalue 36 pays for the mass in (HT3).
Keep the full energy for angular degrees four and above.
-/

public section

namespace HarmonicMap

/-- Joint allocation from (RE11) to the even strong spherical terms. -/
theorem self_hb_even_spectrum {m : ℕ → ℕ → ℝ} {N M E : ℕ → ℝ} {a g b c : ℝ}
    (hn : ∀ j i, 0 ≤ m j i) (hz : ∀ j i, j < i → m j i = 0)
    (ho : ∀ j i, m (2 * j + 1) i = 0)
    (hr : ∀ j, (∑ i ∈ Finset.range (j + 1), m j i) = N j)
    (hs : Summable (fun j => sphericalEigenvalue 6 (2 * j + 4) * N (2 * j + 4)))
    (hm : ∀ i, HasSum (fun j => m j i) (M i))
    (hd : ∀ i, Summable (fun j => sphericalEigenvalue 6 j * m j i))
    (he : ∀ i, E i ≤ ∑' j, sphericalEigenvalue 6 j * m j i)
    (hE : ∀ i, 0 ≤ E i) (hg : 0 ≤ g) (hga : g ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hc : 0 ≤ c) (hc' : c ≤ 12.48) :
    Summable (fun i => E (i + 4)) ∧
    a * (E 0 - 14 * m 2 0) + (g * (E 1 - 5.12 * M 1) + 8.88 * (a - g) * M 1) +
      b * (E 2 - (1.52 + c) * M 2) + a * (36 * M 3 + ∑' i, E (i + 4)) ≤
      a * (∑' j, sphericalEigenvalue 6 (2 * j + 4) * N (2 * j + 4)) +
        8.88 * a * m 2 1 + (12.48 - c) * a * m 2 2 := by
  let C := fun i => ∑' j : ℕ, sphericalEigenvalue 6 (2 * j + 4) * m (2 * j + 4) i
  have ha := hg.trans hga
  obtain ⟨sC, hC⟩ := self_hb_column_sum hn hz hr hs
  have h (i) : E i ≤ 14 * m 2 i + C i := by
    have hs' := (hd i).comp_injective (i := fun j => 2 * j + 4) (fun _ _ h => by simpa using h)
    have h' := (he i).trans (self_cyl_reindex_even (hd i) hs'
      (fun j => by rw [ho j, mul_zero]) (fun _ => le_rfl))
    simpa only [show sphericalEigenvalue 6 0 = 0 by norm_num [sphericalEigenvalue],
      show sphericalEigenvalue 6 2 = 14 by norm_num [sphericalEigenvalue], zero_mul,
      zero_add, Function.comp_apply] using h'
  have h₃ : 36 * M 3 ≤ C 3 := by
    have s₃ : Summable (fun j => sphericalEigenvalue 6 (2 * j + 4) * m (2 * j + 4) 3) :=
      (hd 3).comp_injective (i := fun j => 2 * j + 4) (fun _ _ h => by simpa using h)
    have h' := self_cyl_reindex_even ((hm 3).summable.mul_left 36) s₃
      (fun j => by rw [ho j, mul_zero])
      (fun j => mul_le_mul_of_nonneg_right (self_cyl_lambda_even j) (hn _ 3))
    rwa [tsum_mul_left, (hm 3).tsum_eq, hz 0 3 (by decide), hz 2 3 (by decide),
      mul_zero, zero_add, zero_add] at h'
  have ht (i : ℕ) : E (i + 4) ≤ C (i + 4) := by
    simpa only [hz 2 (i + 4) (by omega), mul_zero, zero_add] using h (i + 4)
  have st : Summable (fun i => C (i + 3)) := sC.comp_injective
    (i := fun i : ℕ => i + 3) (fun _ _ hi => Nat.add_right_cancel hi)
  have st' : Summable (fun i => C (i + 4)) := (summable_nat_add_iff 1).mpr st
  have se := Summable.of_nonneg_of_le (fun i => hE (i + 4)) ht st'
  have htail : 36 * M 3 + (∑' i, E (i + 4)) ≤ ∑' i, C (i + 3) := by
    refine (add_le_add h₃ (se.tsum_le_tsum ht st')).trans_eq ?_
    simpa only [Finset.sum_range_one] using st.sum_add_tsum_nat_add 1
  have h₀ : E 0 - 14 * m 2 0 ≤ C 0 := by linarith only [h 0]
  have h₁ := self_hb_one_price (fun j => hn j 1) (hm 1) (hz 0 1 (by decide))
    (fun j => ho j 1) (hd 1) (he 1) hg hga
  have h₂ := self_hb_two_even_price (fun j => hn j 2) (hm 2) (hz 0 2 (by decide))
    (fun j => ho j 2) (hd 2) (he 2) hb hba hc hc'
  refine ⟨se, ?_⟩
  unfold C at h₀ htail
  linarith only [mul_le_mul_of_nonneg_left h₀ ha, h₁, h₂,
    mul_le_mul_of_nonneg_left htail ha, mul_le_mul_of_nonneg_left hC ha]

end HarmonicMap
