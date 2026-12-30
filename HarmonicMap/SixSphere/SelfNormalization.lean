module

public import HarmonicMap.SixSphere.SelfInitialScalar

/-!
# III.1.3: passing from the matched tests to the normalized bounds

Divide by `c = 1 - B` as in (16)–(18). In the project's notation `X_i = D_i - 8 R_i`,
so the residual terms in `L_i` are `9 R_i + X_i / 5`.
-/

public section

namespace HarmonicMap

/-- Normalization of the two matched tests for `r ≥ 1.55`. -/
theorem self_bounds_of_tests {E B s g S : ℝ} {l G m R X M : Fin 7 → ℝ}
    (hB : 0 ≤ B) (hc : 0 < 1 - B) (hr : 1.55 ≤ E / (1 - B) - 6)
    (hμ : B / (1 - B) ≤ (E / (1 - B) - 6) / 11)
    (hanti : Antitone l) (hl : ∀ i, 0 ≤ l i)
    (hls : ∑ i, l i = 7 * s) (hs : 8 * (1 - B - s) ≤ E - 6 * (1 - B)) (h1 : l 0 < 0.2943 * E)
    (h2 : l 0 + l 1 < 0.55 * E) (hG0 : ∀ i, 0 ≤ G i) (hm0 : ∀ i, 0 ≤ m i) (hR0 : ∀ i, 0 ≤ R i)
    (hX0 : ∀ i, 0 ≤ X i)
    (hG : ∀ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → ∑ i, w i = 3 →
      ((∑ i, w i * G i) - 3 / 7 * E) ^ 2 * (63 / 81)
        ≤ 50 / 147 * (355 / 72 * E - 21 / 81 * E ^ 2))
    (hm : ∑ i, m i ≤ B)
    (hC0 : ∀ i, 0 ≤ 6.25 * (1 - B) - E + 47 / 28 * l i + 35.75 * R i + 3 * X i)
    (hC : ∑ i, (6.25 * (1 - B) - E + 47 / 28 * l i + 35.75 * R i + 3 * X i)
      ≤ 37.5 * (1 - B) - 4 * E)
    (hg : g = 37.5 - 4 * E - 4725 / 146 * B) (hg0 : 0 ≤ g)
    (hM : ∀ i, M i = 5.5 + l i + G i + 5 * m i + 9 * R i + 0.2 * X i)
    (hS : S = ∑ i, l i / M i) (h17 : S * ((22.5 / 7) ^ 2 + 2 / 7 * g) ≤ g)
    (hG1 : ∀ i, G i = 0 → l i = 0)
    (h16 : 81 / 49 * ∑ i, l i / G i ≤ 37.5 - 4 * E - 225 * B / (1 + 5 * (B + 0.055 * E))) :
    E / (1 - B) - 6 < 1.8 ∧ B / (1 - B) < 0.10 := by
  set c := 1 - B with hcB
  set μ := B / c with hμB
  set r := E / c - 6 with hrE
  have hBμ : B = μ * c := by rw [hμB]; field_simp
  have hEr : E = (6 + r) * c := by rw [hrE]; field_simp; ring
  have hc1 : c * (1 + μ) = 1 := by linarith only [hBμ, hcB]
  have hci : 1 / c = 1 + μ := by rw [div_eq_iff hc.ne']; linarith only [hc1]
  have hμ0 : 0 ≤ μ := div_nonneg hB hc.le
  have sdiv : ∀ (f : Fin 7 → ℝ), ∑ i, f i / c = (∑ i, f i) / c := fun f => by
    rw [Finset.sum_div]
  have hterm : ∀ i, 1 / 4 - r + 47 / 28 * (l i / c) + 35.75 * (R i / c) + 3 * (X i / c)
      = (6.25 * c - E + 47 / 28 * l i + 35.75 * R i + 3 * X i) / c := fun i => by
    rw [hEr]; field_simp; ring
  refine self_normalized_bounds (r := r) (μ := μ) (g := g / c)
    (σ := fun i => l i / c) (G := fun i => G i / c) (m := fun i => m i / c) (R := fun i => R i / c)
    (X := fun i => X i / c) hr hμ0 hμ
    (fun i j hij => div_le_div_of_nonneg_right (hanti hij) hc.le)
    (fun i => div_nonneg (hl i) hc.le) ?_ ?_ ?_ (fun i => div_nonneg (hG0 i) hc.le)
    (fun i => div_nonneg (hm0 i) hc.le) (fun i => div_nonneg (hR0 i) hc.le)
    (fun i => div_nonneg (hX0 i) hc.le) ?_ ?_ ?_ ?_ ?_ (div_nonneg hg0 hc.le) ?_ ?_ ?_
  · rw [sdiv, hls, le_div_iff₀ hc]
    rw [hEr] at hs
    linarith
  · rw [div_le_iff₀ hc]; rw [hEr] at h1; linarith
  · rw [← add_div, div_le_iff₀ hc]; rw [hEr] at h2; linarith
  · intro w h0 h1 hw
    have h := hG w h0 h1 hw
    have e1 : ∑ i, w i * (G i / c) = (∑ i, w i * G i) / c := by
      rw [← sdiv]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    have hc2 : 0 < c ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hc2
    have e2 : ((∑ i, w i * G i) / c - 3 / 7 * (6 + r)) ^ 2
          * (63 / 81) * c ^ 2
        = ((∑ i, w i * G i) - 3 / 7 * E) ^ 2 * (63 / 81) := by
      rw [hEr]; field_simp
    have e3 : 50 / 147 * ((355 / 72) * ((6 + r) * (1 + μ))
        - 21 / 81 * (6 + r) ^ 2) * c ^ 2
        = 50 / 147 * ((355 / 72) * E
          - 21 / 81 * E ^ 2) := by
      rw [hEr]
      linear_combination (50 / 147 * (355 / 72) * (6 + r) * c) * hc1
    rw [e2, e3]
    exact h
  · rw [sdiv, div_le_iff₀ hc]; linarith
  · intro i
    rw [hterm]
    exact div_nonneg (hC0 i) hc.le
  · simp only [hterm]
    rw [sdiv, div_le_iff₀ hc]
    refine hC.trans (le_of_eq ?_)
    rw [hEr]; ring
  · rw [div_eq_iff hc.ne', hg, hBμ, hEr]
    linear_combination (-37.5 : ℝ) * hc1
  · have hMc : ∀ i, 5.5 * (1 + μ) + l i / c + G i / c + 5 * (m i / c) + 9 * (R i / c)
        + 0.2 * (X i / c) = M i / c := fun i => by rw [hM, ← hci]; ring
    simp only [hMc, div_div_div_cancel_right₀ hc.ne', ← hS]
    rw [le_div_iff₀ hc, mul_assoc, add_mul, mul_assoc, mul_comm (1 + μ), hc1, mul_one,
      mul_assoc, div_mul_cancel₀ _ hc.ne']
    exact h17
  · intro i hi
    rw [hG1 i ((div_eq_zero_iff.mp hi).resolve_right hc.ne'), zero_div]
  · simp only [div_div_div_cancel_right₀ hc.ne']
    have hr0 : 0 ≤ r := by linarith
    have hd : 0 < 1 + 0.275 * (6 + r) + 6 * μ := by positivity
    have hden : 1 + 5 * (B + 0.055 * E) = c * (1 + 0.275 * (6 + r) + 6 * μ) := by
      rw [hBμ, hEr]; linear_combination (-1 : ℝ) * hc1
    have h := mul_le_mul_of_nonneg_right h16 (show 0 ≤ 1 + μ by positivity)
    rw [mul_right_comm] at h
    refine h.trans (le_of_eq ?_)
    rw [hden, hBμ, hEr, show 225 * (μ * c) / (c * (1 + 0.275 * (6 + r) + 6 * μ)) =
      225 * μ / (1 + 0.275 * (6 + r) + 6 * μ) by field_simp]
    have hfrac : 37.5 * (5 - 0.275 * (6 + r)) * μ / (1 + 0.275 * (6 + r) + 6 * μ)
        = 225 * μ / (1 + 0.275 * (6 + r) + 6 * μ) * (1 + μ) - 37.5 * μ := by
      field_simp; ring
    rw [hfrac]
    linear_combination (-4 * (6 + r)) * hc1

end HarmonicMap
