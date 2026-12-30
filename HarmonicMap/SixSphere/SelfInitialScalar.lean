module

public import HarmonicMap.SixSphere.SelfComparison
public import HarmonicMap.SixSphere.InitialScalar

/-!
# III.1.3: the first reduction of the normalized energy

The two tests (16) and (17), after the enlargement (18), imply (19). The first
comparison controls the mean for `r ≥ 1.55`. For `r ≥ 1.8` it gives `μ < 0.075`,
which makes the second comparison impossible.
-/

public section

namespace HarmonicMap

-- First line of (19), retaining the zero-denominator convention from (16).
private theorem self_first_upper {r μ τ L : ℝ} {σ G w : Fin 7 → ℝ} (hr : 1.55 ≤ r)
    (hμ0 : 0 ≤ μ) (hσ0 : ∀ i, 0 ≤ σ i) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hG0 : ∀ i, 0 ≤ G i) (hG1 : ∀ i, G i = 0 → σ i = 0) (w0 : ∀ i, 0 ≤ w i)
    (hL : L ≤ (∑ i, √(w i * (τ * σ i))) ^ 2) (hA : ∑ i, w i * G i ≤ 0.89 * (6 + r))
    (h : 81 / 49 * (1 + μ) * ∑ i, σ i / G i ≤ 13.5 - 4 * r
      - 37.5 * (5 - 0.275 * (6 + r)) * μ / (1 + 0.275 * (6 + r) + 6 * μ)) :
    L * (81 / 49 * (1 + μ)) * (1 + 0.275 * (6 + r) + 6 * μ) ≤
      0.89 * (6 + r) * ((13.5 - 4 * r) * (1 + 0.275 * (6 + r) + 6 * μ)
        - 37.5 * (5 - 0.275 * (6 + r)) * μ) := by
  have hCS := sq_sum_sqrt_le w0 (fun i => mul_nonneg hτ0.le (hσ0 i)) hG0 fun i hi => by
    rw [hG1 i hi, mul_zero]
  have hQ : ∑ i, τ * σ i / G i ≤ ∑ i, σ i / G i :=
    Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (hσ0 i) hτ1) (hG0 i)
  have hA0 : 0 ≤ ∑ i, w i * G i := Finset.sum_nonneg fun i _ => mul_nonneg (w0 i) (hG0 i)
  have hQ0 : 0 ≤ ∑ i, σ i / G i := Finset.sum_nonneg fun i _ => div_nonneg (hσ0 i) (hG0 i)
  have hl := (hL.trans hCS).trans (mul_le_mul hQ hA hA0 hQ0)
  have hr0 : 0 ≤ r := by linarith
  have hd : 0 < 1 + 0.275 * (6 + r) + 6 * μ := by positivity
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hd] at h
  have hk := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 81 / 49 * (1 + μ) * (1 + 0.275 * (6 + r) + 6 * μ) by positivity)
  linarith only [hk, mul_le_mul_of_nonneg_left h (show 0 ≤ 0.89 * (6 + r) by positivity)]

/-- **(20)** together with the mean estimate used in (21), in normalized variables. -/
theorem self_normalized_bounds {r μ g : ℝ} {σ G m R X : Fin 7 → ℝ}
    (hr : 1.55 ≤ r) (hμ0 : 0 ≤ μ) (hμ : μ ≤ r / 11)
    (hσ : Antitone σ) (hσ0 : ∀ i, 0 ≤ σ i) (hs : 7 - 7 * r / 8 ≤ ∑ i, σ i)
    (h1 : σ 0 ≤ 0.2943 * (6 + r)) (h2 : σ 0 + σ 1 ≤ 0.55 * (6 + r))
    (hG0 : ∀ i, 0 ≤ G i) (hm0 : ∀ i, 0 ≤ m i) (hR0 : ∀ i, 0 ≤ R i) (hX0 : ∀ i, 0 ≤ X i)
    (hG : ∀ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → ∑ i, w i = 3 →
      ((∑ i, w i * G i) - 3 / 7 * (6 + r)) ^ 2 * (63 / 81)
        ≤ 50 / 147 * (355 / 72 * ((6 + r) * (1 + μ)) - 21 / 81 * (6 + r) ^ 2))
    (hm : ∑ i, m i ≤ μ)
    (hC0 : ∀ i, 0 ≤ 1 / 4 - r + 47 / 28 * σ i + 35.75 * R i + 3 * X i)
    (hC : ∑ i, (1 / 4 - r + 47 / 28 * σ i + 35.75 * R i + 3 * X i) ≤ 13.5 - 4 * r)
    (hg : g = 13.5 - 4 * r + 375 / 73 * μ) (hg0 : 0 ≤ g)
    (h17 : (∑ i, σ i / (5.5 * (1 + μ) + σ i + G i + 5 * m i + 9 * R i + 0.2 * X i))
        * ((22.5 / 7) ^ 2 * (1 + μ) + 2 / 7 * g) ≤ g)
    (hG1 : ∀ i, G i = 0 → σ i = 0)
    (h16 : 81 / 49 * (1 + μ) * ∑ i, σ i / G i ≤ 13.5 - 4 * r
      - 37.5 * (5 - 0.275 * (6 + r)) * μ / (1 + 0.275 * (6 + r) + 6 * μ)) :
    r < 1.8 ∧ μ < 0.10 := by
  have hγ : 0 ≤ 13.5 - 4 * r := (Finset.sum_nonneg fun i _ => hC0 i).trans hC
  have hu : r ≤ 27 / 8 := by linarith
  rcases lt_or_ge r 1.8 with hr' | hr'
  · refine ⟨hr', ?_⟩
    by_contra! h
    obtain ⟨τ, w, hτ0, hτ1, -, w0, w1, w3, hL⟩ := self_slot_weights hr hu
      (Or.inl ⟨hr'.le, rfl⟩) hσ hσ0 hs h1 h2
    have hA := (self_weighted_mass (by linarith) (by linarith) (hG w w0 w1 w3)).1
    exact (self_first_comparison hr hu (Or.inl ⟨hr'.le, rfl, h⟩)).not_ge
      (self_first_upper hr hμ0 hσ0 hτ0 hτ1 hG0 hG1 w0 hL hA h16)
  obtain ⟨τ, w, hτ0, hτ1, hsum, w0, w1, w3, hL⟩ := self_slot_weights hr hu
    (Or.inr ⟨hr', rfl⟩) hσ hσ0 hs h1 h2
  obtain ⟨hA, hA'⟩ := self_weighted_mass (by linarith) (by linarith) (hG w w0 w1 w3)
  have hμ' : μ < 0.075 := by
    by_contra! h
    exact (self_first_comparison hr hu (Or.inr ⟨hr', rfl, h⟩)).not_ge
      (self_first_upper hr hμ0 hσ0 hτ0 hτ1 hG0 hG1 w0 hL hA h16)
  have hB := hA' (by linarith) hμ'.le
  exfalso
  apply (self_second_comparison hr' hμ0 hμ'.le hg).not_ge
  have hx : 0 ≤ r - 4 / 3 := by linarith
  have he : 4 / 3 + (r - 4 / 3) = r := by ring
  have hn : 22 / 3 + (r - 4 / 3) = 6 + r := by ring
  have ht : 7 - 7 * r / 8 = 35 / 6 - 7 / 8 * (r - 4 / 3) := by ring
  have key := second_comparison_upper_of_nonneg (j := 0) (a := 0.86) le_rfl hx hμ0 hg0 ht
    hτ0 hτ1 hσ0 hsum hG0 hm0 hR0 hX0 w0 w1 w3 hL hm (by rw [he]; exact hC0)
      (by rw [he]; norm_num at hC ⊢; exact hC)
      (by norm_num at h17 ⊢; exact h17) (by rw [hn]; exact hB)
  norm_num at key ⊢
  exact key

end HarmonicMap
