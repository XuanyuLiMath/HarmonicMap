-- Compiled 2026-12-16 with hypothesis `hJ : s ^ 2 ≤ (1 / 4 * N) * H` (the declaration has `N / 4 * H`; adapt with `ring_nf`
-- or `by linarith`). A proof of the leaf `energy_le_of_pairing_d4`.
theorem energy_defect_polynomial_d4 {c s E N M H : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hsc : s ≤ c)
    (hdef : 6 * (c - s) ≤ E - 4 * c) (hH0 : 0 ≤ H) (hH : H ≤ 9 * c - 2 * E) (hN : 0 ≤ N)
    (hstress : 2 * N + 3 * M = 5 * s * E) (hCS : (4 * s) ^ 2 ≤ E * M)
    (hJ : s ^ 2 ≤ (1 / 4 * N) * H) : E ≤ 4 * c := by
  -- `x = E - 4c ≥ 0`, `y = c - s ≥ 0`, `6 y ≤ x`, `x ≤ c / 2`
  have hE : 4 * c ≤ E := by nlinarith
  have hEpos : 0 < E := by linarith
  have hspos : 0 < s := by nlinarith
  -- `E N ≤ (5 s E² - 48 s²) / 2`
  have h1 : 2 * (E * N) ≤ 5 * s * E ^ 2 - 48 * s ^ 2 := by nlinarith
  have hEN : 0 ≤ E * N := by positivity
  have hK : 0 ≤ 9 * c - 2 * E := hH0.trans hH
  have h2 : 4 * (s ^ 2 * E) ≤ (E * N) * (9 * c - 2 * E) := by
    have := mul_le_mul_of_nonneg_left hJ hEpos.le
    have h3 : (E * N) * H ≤ (E * N) * (9 * c - 2 * E) := mul_le_mul_of_nonneg_left hH hEN
    nlinarith
  have h4 : 8 * (s * E) ≤ (5 * E ^ 2 - 48 * s) * (9 * c - 2 * E) := by
    have h5 : 2 * ((E * N) * (9 * c - 2 * E)) ≤ (5 * s * E ^ 2 - 48 * s ^ 2) * (9 * c - 2 * E) := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hK]
    have h6 : s * (8 * (s * E)) ≤ s * ((5 * E ^ 2 - 48 * s) * (9 * c - 2 * E)) := by nlinarith
    exact le_of_mul_le_mul_left h6 hspos
  by_contra hcon
  rw [not_le] at hcon
  -- use `c ≤ 1` to homogenize, then `s ≥ c - (E - 4 c) / 6`
  have h7 : c * (5 * E ^ 2 * (9 * c - 2 * E)) ≤ 5 * E ^ 2 * (9 * c - 2 * E) := by
    have : 0 ≤ 5 * E ^ 2 * (9 * c - 2 * E) := by positivity
    nlinarith
  have h8 : c * s * (48 * (9 * c - 2 * E) + 8 * E) ≤ 5 * E ^ 2 * (9 * c - 2 * E) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hc.le]
  have hs6 : c - (E - 4 * c) / 6 ≤ s := by linarith
  have h9 : c * (c - (E - 4 * c) / 6) * (48 * (9 * c - 2 * E) + 8 * E)
      ≤ c * s * (48 * (9 * c - 2 * E) + 8 * E) := by
    have : 0 ≤ 48 * (9 * c - 2 * E) + 8 * E := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs6 hc.le) this
  obtain ⟨x, hx⟩ : ∃ x, x = E - 4 * c := ⟨_, rfl⟩
  have hEx : E = 4 * c + x := by linarith
  have hx0 : 0 < x := by linarith
  subst hEx
  have h10 : 0 < 56 / 3 * (c ^ 2 * x) + 269 / 3 * (c * x ^ 2) + 10 * x ^ 3 := by positivity
  nlinarith [h8.trans' h9]

