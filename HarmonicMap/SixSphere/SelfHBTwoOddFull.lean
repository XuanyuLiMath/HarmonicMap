module

public import HarmonicMap.SixSphere.SelfHBTwoOddJoin
public import HarmonicMap.SixSphere.SelfHBOddTail
import Mathlib.Tactic.Linarith

/-!
# The odd spherical reserve above angular degree two

III.5B.2 and III.5D.2–4 of `main.tex`. In (RE11), the zonal, quadratic and
even angular tail use a single odd reflection series.
-/

public section

namespace HarmonicMap

/-- Keep the full even angular tail from degree four, alongside (OC1) and (FO3). -/
theorem self_hb_two_odd_full {v z n : ℕ → ℝ} {m : ℕ → ℕ → ℝ} {E : ℕ → ℝ} {a X : ℝ}
    (ha : 0 ≤ a) (hv : ∀ j, 0 ≤ v j) (hz : ∀ j, 0 ≤ z j)
    (hm : ∀ j i, 0 ≤ m j i) (hl : ∀ j i, j < 2 * i + 4 → m j i = 0)
    (ho : ∀ j i, m (2 * j) i = 0)
    (he : ∀ i, 0 ≤ E i) (h : ∀ i, E i ≤ ∑' j, sphericalEigenvalue 6 j * m j i) :
    let r := fun j => ∑ i ∈ Finset.range (j + 1), m j i
    let c := fun i => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let F := fun (x : ℕ → ℝ) i => c i * x (2 * i + 7)
    let A := fun (x : ℕ → ℝ) => 13.5 * x 3 + 51 * x 5 + ∑' i, F x i
    (∀ j, Odd j → z j + v j + r j ≤ n j) →
    Summable (F n) → X ≤ a * A v → Summable (F z) ∧ Summable E ∧
      X + a * A z + a * (∑' i, E i) ≤ a * A n := by
  intro r c F A hb hn hx
  let w := fun j => z j + r j
  have hr (j) : 0 ≤ r j := Finset.sum_nonneg (fun i _ => hm j i)
  have hw (j) : 0 ≤ w j := add_nonneg (hz j) (hr j)
  have hb' (j) (hj : Odd j) : w j + v j ≤ n j := by
    unfold w
    linarith only [hb j hj]
  obtain ⟨sw, hw'⟩ := self_hb_two_odd_join (n := n) ha hv hw hb' hn hx
  have sz : Summable (F z) := by
    have hc (i) : 0 ≤ c i := by unfold c; linarith only [self_cyl_lambda_odd i]
    exact Summable.of_nonneg_of_le (fun i => mul_nonneg (hc i) (hz _))
      (fun i => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hr _)) (hc i)) sw
  obtain ⟨sr, hr'⟩ := self_hb_two_odd_join (m := z) (z := r) (n := w) ha hz hr
    (fun j _ => (add_comm (r j) (z j)).le) sw (le_refl (a * A z))
  obtain ⟨se, he'⟩ := self_hb_odd_tail hm hl ho he h sr
  refine ⟨sz, se, ?_⟩
  rw [add_assoc]
  exact (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_of_nonneg_left he' ha)).trans
    hr')).trans hw'

end HarmonicMap
