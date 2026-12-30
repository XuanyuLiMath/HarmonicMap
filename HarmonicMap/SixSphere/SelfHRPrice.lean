module

public import HarmonicMap.SixSphere.SelfHRTail
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Tactic.Linarith

/-!
# Reserving the odd linear and higher columns together

III.3B.3 and III.5B.2 of `main.tex`. For (RE12) keep the entire special
fifth-degree price. In degrees from seven onwards, the two parts
share the same eigenvalue weight.
-/

public section

namespace HarmonicMap

/-- The even reflection pays for the odd tail and retains angular degree one. -/
theorem self_hr_price {m : ℕ → ℕ → ℝ} {E n l : ℕ → ℝ} {N : ℝ}
    (hm : ∀ j i, 0 ≤ m j i) (hz : ∀ j i, j < 2 * i + 5 → m j i = 0)
    (ho : ∀ j i, m (2 * j) i = 0) (hl : ∀ j, 0 ≤ l j)
    (he : ∀ i, 0 ≤ E i) (h : ∀ i, E i ≤ ∑' j, sphericalEigenvalue 6 j * m j i) :
    let r := fun j => ∑ i ∈ Finset.range (j + 1), m j i
    let F := fun (x : ℕ → ℝ) i => sphericalEigenvalue 6 (2 * i + 7) * x (2 * i + 7)
    (∀ j, Odd j → l j + r j ≤ n j) →
    18.8 * l 5 + 30 * r 5 ≤ 18.8 * (n 5 - N) + 30 * N →
    Summable (F n) →
      Summable (F l) ∧ Summable E ∧
      18.8 * l 5 + 0.60 * (∑' i, F l i) + 0.60 * (∑' i, E i) ≤
        18.8 * (n 5 - N) + 30 * N + 0.60 * (∑' i, F n i) := by
  intro r F hb h₅ hs
  have hl' (i) : 0 ≤ F l i := mul_nonneg (eig6_nonneg _) (hl _)
  have hr' (i) : 0 ≤ F r i := mul_nonneg (eig6_nonneg _)
    (Finset.sum_nonneg fun j _ => hm _ j)
  have h₇ (i) : F l i + F r i ≤ F n i := by
    unfold F
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hb _ ⟨i + 3, by omega⟩) (eig6_nonneg _)
  have sl : Summable (F l) :=
    Summable.of_nonneg_of_le hl' (fun i => (le_add_of_nonneg_right (hr' i)).trans (h₇ i)) hs
  have sr : Summable (F r) :=
    Summable.of_nonneg_of_le hr' (fun i => (le_add_of_nonneg_left (hl' i)).trans (h₇ i)) hs
  have hF := (sl.add sr).tsum_le_tsum h₇ hs
  rw [sl.tsum_add sr] at hF
  obtain ⟨se, he'⟩ := self_hr_tail hm hz ho he h sr
  change (∑' i, E i) ≤ 50 * r 5 + ∑' i, F r i at he'
  exact ⟨sl, se, by linarith only [hF, he', h₅]⟩

end HarmonicMap
