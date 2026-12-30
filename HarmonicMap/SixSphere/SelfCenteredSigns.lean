module

public import HarmonicMap.SixSphere.SelfEASplit

/-!
# Signs and size of the centered entries

III.1.14, `main.tex` lines 7852–7868 and 7906–7916.
-/

public section

namespace HarmonicMap

/-- Negative corrections occur only on axes whose first harmonic has
squared length above one. The last of the first six axes controls the maximum. -/
theorem self_centered_signs {x p : Fin 7 → ℝ} (hx : Antitone x) (hs : ∑ i, x i = 7)
    (h₆ : 0.45 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.20) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp : ∀ i : Fin 6, p i.castSucc = -τ * (x i.castSucc - (7 - x (Fin.last 6)) / 6) /
      x i.castSucc) (hp₇ : p (Fin.last 6) = 0) {s : ℝ} (hs' : 0.932 ≤ s) :
    let l := x (Fin.last 6)
    let y := (7 - l) / 6
    let v := spread x - (1 - l) ^ 2 / 6
    0 ≤ v ∧ 0 ≤ τ * (y - x 5) ∧
    (∀ i, x i * p i ≤ τ * (y - x 5)) ∧
    (∀ i, x i * p i < 0 → 1 ≤ s * x i) := by
  intro l y v
  have hy : 6.8 / 6 ≤ y := by unfold y l; linarith only [hl]
  have hx₅ (i : Fin 6) : x 5 ≤ x i.castSucc := hx (Nat.le_of_lt_succ i.isLt)
  have hx' : x 5 ≤ y := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hx₅ i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    rw [Fin.sum_univ_castSucc] at hs
    unfold y l
    linarith only [h, hs]
  have hm := mul_nonneg hτ (sub_nonneg.mpr hx')
  have hp' (i : Fin 6) : x i.castSucc * p i.castSucc = τ * (y - x i.castSucc) := by
    have hxi : 0 < x i.castSucc := lt_of_lt_of_le (by norm_num) (h₆.trans (hx₅ i))
    rw [hp i, mul_div_cancel₀ _ hxi.ne']
    unfold y l
    ring
  refine ⟨?_, hm, ?_, ?_⟩
  · have hv : ∑ i : Fin 6, (x i.castSucc - y) ^ 2 = 7 * v :=
      (self_ea_split hs (hl.trans (by norm_num))).1
    linarith only [hv, Finset.sum_nonneg (s := Finset.univ) fun (i : Fin 6) _ =>
      sq_nonneg (x i.castSucc - y)]
  · refine Fin.lastCases ?_ (fun i => ?_)
    · rwa [hp₇, mul_zero]
    · rw [hp']
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hx₅ i) y) hτ
  · refine Fin.lastCases ?_ (fun i => ?_)
    · rw [hp₇, mul_zero]
      exact fun h => (lt_irrefl _ h).elim
    · rw [hp']
      intro h
      have hi : y ≤ x i.castSucc := le_of_not_gt fun h' =>
        h.not_ge (mul_nonneg hτ (sub_nonneg.mpr h'.le))
      have hsi := mul_le_mul hs' (hy.trans hi) (by norm_num)
        (show 0 ≤ s from le_trans (by norm_num) hs')
      linarith only [hsi]

end HarmonicMap
