module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The scalar inequalities of the projection estimates

`main.tex` lines 985–1019 and 2836–2872: real numbers only.

* `sum_mul_weight_sub_le` is the comparison with aligned eigenvalues, for ranks `p = 1, 2`. With
  `l_1 ≥ l_2` the two largest numbers, `∑ l_i m_i ≤ x l_1 + (1 - x) (l_1 + l_2)` for `p = 2`, and
  the square root is concave.
* `projection_scalar` is (E.A6), with the monotonicity in `j = k - 6`.
* `axis_scalar` contains the lower bounds for the energy fraction of an axis. In place of the
  convexity of `T_p(y, E)` two tangent lines with rational coefficients are used
  (`tangent_minimized`, `tangent_six`).
* `fraction_scalar`, `prefix_one_scalar`, `prefix_two_scalar` are the numerical exclusions.
-/

@[expose] public section

namespace HarmonicMap

/-- For `s ⊆ {1, …, 6}` the sum of `l_i - (mean)` over `s` is bounded by the trace-free norm. -/
theorem sum_sub_mean_le (l : Fin 6 → ℝ) (s : Finset (Fin 6)) :
    ∑ i ∈ s, l i - s.card * (∑ i, l i) / 6
      ≤ √((s.card : ℝ) - (s.card : ℝ) ^ 2 / 6) * √(∑ i, l i ^ 2 - (∑ i, l i) ^ 2 / 6) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (if i ∈ s then (1 : ℝ) else 0) - s.card / 6) fun i => l i - (∑ i, l i) / 6
  have e1 : ∑ i, ((if i ∈ s then (1 : ℝ) else 0) - s.card / 6) * (l i - (∑ i, l i) / 6)
      = ∑ i ∈ s, l i - s.card * (∑ i, l i) / 6 := by
    simp only [sub_mul, mul_sub, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have e2 : ∑ i, ((if i ∈ s then (1 : ℝ) else 0) - s.card / 6) ^ 2
      = (s.card : ℝ) - (s.card : ℝ) ^ 2 / 6 := by
    have : ∀ i, ((if i ∈ s then (1 : ℝ) else 0) - s.card / 6) ^ 2
        = (if i ∈ s then (1 : ℝ) else 0) * (1 - s.card / 3) + (s.card / 6) ^ 2 := fun i => by
      split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have e3 : ∑ i, (l i - (∑ i, l i) / 6) ^ 2 = ∑ i, l i ^ 2 - (∑ i, l i) ^ 2 / 6 := by
    have : ∀ i, (l i - (∑ i, l i) / 6) ^ 2
        = l i ^ 2 - l i * ((∑ i, l i) / 3) + ((∑ i, l i) / 6) ^ 2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [e1, e2, e3] at h
  have h2 : (0 : ℝ) ≤ (s.card : ℝ) - (s.card : ℝ) ^ 2 / 6 := by rw [← e2]; positivity
  rw [← Real.sqrt_mul h2]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- `(1 - x) √a + x √b ≤ √((1 - x) a + x b)`: the square root is concave. -/
theorem sqrt_convex_combination_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : (1 - x) * √a + x * √b ≤ √((1 - x) * a + x * b) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [mul_nonneg (mul_nonneg hx0 (sub_nonneg.2 hx1)) (sq_nonneg (√a - √b))]

/-- **The aligned eigenvalues** (`main.tex` lines 985–1001) for ranks `p = 1, 2`: six numbers
`l_i ≥ 0` and weights `0 ≤ m_i ≤ 1` with `∑ m_i ≤ p - x`. -/
theorem sum_mul_weight_sub_le {p : ℕ} (hp : p = 1 ∨ p = 2) {l m : Fin 6 → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hm0 : ∀ i, 0 ≤ m i) (hm1 : ∀ i, m i ≤ 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hm : ∑ i, m i ≤ p - x) :
    ∑ i, l i * m i - (∑ i, l i) * (p - x) / 6
      ≤ √(∑ i, l i ^ 2 - (∑ i, l i) ^ 2 / 6) * √((p : ℝ) - p ^ 2 / 6 - (7 - 2 * p) / 6 * x) := by
  set σ := √(∑ i, l i ^ 2 - (∑ i, l i) ^ 2 / 6) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image Finset.univ l ⟨0, Finset.mem_univ _⟩
  have a1 := sum_sub_mean_le l {i₁}
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul, one_pow] at a1
  rw [← hσ] at a1
  rcases hp with rfl | rfl
  · have h1 : ∑ i, l i * m i ≤ l i₁ * (1 - x) := by
      calc ∑ i, l i * m i ≤ ∑ i, l i₁ * m i := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hi₁ i (Finset.mem_univ i)) (hm0 i)
        _ = l i₁ * ∑ i, m i := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using hm) (hl i₁)
    have h2 := sqrt_convex_combination_le (a := 1 - 1 / 6) (b := 0) (by norm_num) le_rfl hx0 hx1
    have h3 : (1 - x) * √(1 - 1 / 6 : ℝ) * σ
        ≤ √((1 : ℝ) - 1 / 6 - 5 / 6 * x) * σ := by
      refine mul_le_mul_of_nonneg_right ?_ hσ0
      have e : (1 - x) * (1 - 1 / 6) + x * 0 = (1 : ℝ) - 1 / 6 - 5 / 6 * x := by ring
      rw [e, Real.sqrt_zero, mul_zero, add_zero] at h2
      exact h2
    have h4 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 hx1)
    push_cast
    have e2 : ((1 : ℝ) - 1 ^ 2 / 6 - (7 - 2 * 1) / 6 * x) = 1 - 1 / 6 - 5 / 6 * x := by ring
    rw [e2, mul_comm σ]
    nlinarith
  · obtain ⟨i₂, hi₂, hi₂'⟩ := Finset.exists_max_image (Finset.univ.erase i₁) l
      (Finset.card_pos.1 (by simp [Finset.card_erase_of_mem]))
    have hne : i₂ ≠ i₁ := Finset.ne_of_mem_erase hi₂
    have a2 := sum_sub_mean_le l {i₁, i₂}
    rw [Finset.sum_pair hne.symm, Finset.card_pair hne.symm, ← hσ] at a2
    push_cast at a2
    have h1 : ∑ i, l i * m i ≤ x * l i₁ + (1 - x) * (l i₁ + l i₂) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at hm ⊢
      have h2 : ∑ i ∈ Finset.univ.erase i₁, l i * m i
          ≤ l i₂ * ∑ i ∈ Finset.univ.erase i₁, m i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hi₂' i hi) (hm0 i)
      have h3 := hi₁ i₂ (Finset.mem_univ _)
      push_cast at hm
      nlinarith [hl i₂, hm1 i₁, mul_nonneg (hl i₂) (sub_nonneg.2 hm),
        mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 (hm1 i₁))]
    have h2 := sqrt_convex_combination_le (a := 2 - 2 ^ 2 / 6) (b := 1 - 1 / 6) (by norm_num)
      (by norm_num) hx0 hx1
    have h3 := mul_le_mul_of_nonneg_right h2 hσ0
    have h4 := mul_le_mul_of_nonneg_left a1 hx0
    have h5 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hx1)
    push_cast
    have e2 : ((2 : ℝ) - 2 ^ 2 / 6 - (7 - 2 * 2) / 6 * x)
        = (1 - x) * (2 - 2 ^ 2 / 6) + x * (1 - 1 / 6) := by ring
    rw [e2, mul_comm σ]
    nlinarith

/-- `0 < b` if `0 < a b` and `0 ≤ a`. -/
theorem pos_right_of_mul_pos {a b : ℝ} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
  by_contra hb
  exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ha (not_lt.1 hb)))

/-- **(E.A6)** from the lower bounds for `Z` and `U` and the second row of (E.2), for every
`j = k - 6 ≥ 0` (`main.tex` lines 1003–1019 and 2836–2841). Here `K = ((7T - p)/6)²`,
`P = A_p - B_p C` and `R = A_p - B_p T`. -/
theorem projection_scalar {j E K P R Z U I : ℝ} (hj : 0 ≤ j) (hE : 6 ≤ E) (hK : 0 < K)
    (hR : 0 < R) (hPR : P ≤ 2 * R) (hZ0 : 0 ≤ Z) (hI : E ^ 2 ≤ I)
    (hZ : E ^ 2 * K ≤ Z * P) (hU : E ^ 2 * K ≤ U * (E * R))
    (hrow : 362 / 375 * Z + 15 / 4 * U + j * (7 / 15) ^ 2 * (11 / 36 * I + 5 / 6 * Z)
      ≤ (243 / 200 + 25 / 12 * j * (7 / 15) ^ 2) * E) :
    0 < P ∧ K * (0.794 * E / P + 3.08 / R) ≤ 1 := by
  have hE0 : 0 < E := by linarith
  have hP : 0 < P := by
    have h1 : 0 < Z * P := lt_of_lt_of_le (by positivity) hZ
    exact pos_right_of_mul_pos h1 hZ0
  refine ⟨hP, ?_⟩
  -- the normalized lower bounds
  obtain ⟨z, hz⟩ : ∃ z, z = K * E / P := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = K / R := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have h1 : E * z ≤ Z := by
    rw [hz, ← mul_div_assoc, div_le_iff₀ hP]; nlinarith
  have h2 : E * v ≤ U := by
    rw [hv, ← mul_div_assoc, div_le_iff₀ hR]
    have : E * (E * K) ≤ E * (U * R) := by nlinarith
    exact le_of_mul_le_mul_left this hE0
  have h3 : 3 * v ≤ z := by
    rw [hz, hv, ← mul_div_assoc, div_le_div_iff₀ hR hP]
    have : 3 * P ≤ E * R := by nlinarith
    nlinarith
  have e : K * (0.794 * E / P + 3.08 / R) = 0.794 * z + 3.08 * v := by rw [hz, hv]; ring
  rw [e]
  have hj' : 0 ≤ j * (7 / 15 : ℝ) ^ 2 := by positivity
  have h4 : (362 / 375 * z + 15 / 4 * v + j * (7 / 15) ^ 2 * (5 / 6 * z - 1 / 4)) * E
      ≤ 243 / 200 * E := by
    have h5 : 6 * E ≤ I := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hj'
    have h7 := mul_le_mul_of_nonneg_left h1 hj'
    nlinarith
  have h5 := le_of_mul_le_mul_right h4 hE0
  by_cases h6 : 3 / 10 ≤ z
  · have h7 : 0 ≤ j * (7 / 15 : ℝ) ^ 2 * (5 / 6 * z - 1 / 4) := mul_nonneg hj' (by linarith)
    linarith
  · linarith

/-- The information on one source axis `e` with `l = |A e|² > 0` (`main.tex` lines 2845–2862):
`w = ∫ |∇u|² (u · b)²` and `c = ∫ (u · b)²` for `b = A e / |A e|`, `G = ∫ |Z_e|²` and
`M = ∫ |∇u|² ⟨ξ, e⟩²`. With `s² = (72/49) l / E` the bound minimized over `E` is the first
statement; the last one is the bound at `E = 6`, with positive denominator. -/
theorem axis_scalar {E l w c G M : ℝ} (hE : 6 ≤ E) (hl : 0 < l) (hw : 0 ≤ w) (hG : 0 ≤ G)
    (hs : 2 * G + 5 * M = E) (h1 : 36 / 49 * l ≤ w * M) (h2 : 36 / 49 * l ≤ G * (1 - c))
    (h3 : l / 7 ≤ c) :
    (∃ s, 0 ≤ s ∧ s < 1 ∧ s ^ 2 = 72 / 49 * (l / E) ∧ 35 / 144 * s ^ 4 ≤ w / E * (1 - s) ^ 2) ∧
      0 < 1 - 114 / 49 * (l / E) ∧
      180 / 49 * (l / E) * (1 - 6 / 7 * (l / E)) ≤ w * (1 - 114 / 49 * (l / E)) := by
  have hE0 : 0 < E := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = l / E := ⟨_, rfl⟩
  have hlz : l = z * E := by rw [hz]; field_simp
  have hz0 : 0 < z := by rw [hz]; positivity
  rw [← hz]
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - l / 7 := ⟨_, rfl⟩
  have hq1 : q < 1 := by rw [hq]; linarith
  have hGq : 36 / 49 * l ≤ G * q := h2.trans (mul_le_mul_of_nonneg_left (by rw [hq]; linarith) hG)
  have hq0 : 0 < q := by
    have : 0 < G * q := lt_of_lt_of_le (by positivity) hGq
    exact pos_right_of_mul_pos this hG
  -- `(180/49) z q ≤ w (q - (72/49) z)`
  have star : 180 / 49 * z * q ≤ w * (q - 72 / 49 * z) := by
    have h4 : 36 / 49 * l * q ≤ w * M * q := mul_le_mul_of_nonneg_right h1 hq0.le
    have h5 : w * (72 / 49 * l) ≤ w * (2 * (G * q)) := mul_le_mul_of_nonneg_left (by linarith) hw
    have h6 : (180 / 49 * z * q) * E ≤ (w * (q - 72 / 49 * z)) * E := by
      have e1 : 5 * (w * M * q) = w * (E * q) - w * (2 * (G * q)) := by rw [← hs]; ring
      have e2 : (180 / 49 * z * q) * E = 5 * (36 / 49 * l * q) := by rw [hlz]; ring
      have e3 : (w * (q - 72 / 49 * z)) * E = w * (E * q) - w * (72 / 49 * l) := by rw [hlz]; ring
      rw [e2, e3]; linarith
    exact le_of_mul_le_mul_right h6 hE0
  have hpos : 0 < q - 72 / 49 * z := by
    have : 0 < w * (q - 72 / 49 * z) := lt_of_lt_of_le (by positivity) star
    exact pos_right_of_mul_pos this hw
  have h7 : q ≤ 1 - 6 / 7 * z := by rw [hq, hlz]; nlinarith
  refine ⟨?_, by linarith, ?_⟩
  · refine ⟨√(72 / 49 * z), Real.sqrt_nonneg _, ?_, Real.sq_sqrt (by positivity), ?_⟩
    · rw [Real.sqrt_lt' one_pos]; linarith
    · set s := √(72 / 49 * z) with hsdef
      have hs2 : s ^ 2 = 72 / 49 * z := Real.sq_sqrt (by positivity)
      have h7 : 180 / 49 * z * (1 - q) ≤ w * (1 - s) ^ 2 := by
        have h8 : (180 / 49 * z * q) * (1 - q) ≤ (w * (q - s ^ 2)) * (1 - q) := by
          rw [hs2]; exact mul_le_mul_of_nonneg_right star (by linarith)
        have h9 : w * ((q - s ^ 2) * (1 - q)) ≤ w * (q * (1 - s) ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (q - s)]) hw
        have h10 : (180 / 49 * z * (1 - q)) * q ≤ (w * (1 - s) ^ 2) * q := by linarith
        exact le_of_mul_le_mul_right h10 hq0
      have e4 : s ^ 4 = (72 / 49 * z) ^ 2 := by rw [← hs2]; ring
      have e5 : z * E = 7 * (1 - q) := by rw [← hlz, hq]; ring
      rw [show w / E * (1 - s) ^ 2 = w * (1 - s) ^ 2 / E by ring, le_div_iff₀ hE0, e4]
      have e6 : 35 / 144 * (72 / 49 * z) ^ 2 * E = 180 / 49 * z * (1 - q) := by
        have : 35 / 144 * (72 / 49 * z) ^ 2 * E = 180 / 343 * z * (z * E) := by ring
        rw [this, e5]; ring
      rw [e6]; exact h7
  · -- replace `q = 1 - E z / 7` by the larger number `1 - 6 z / 7`
    have h8 : 180 / 49 * z * q * (1 - 6 / 7 * z) ≤ w * (q - 72 / 49 * z) * (1 - 6 / 7 * z) :=
      mul_le_mul_of_nonneg_right star (by linarith)
    have h9 : w * (72 / 49 * z) * q ≤ w * (72 / 49 * z) * (1 - 6 / 7 * z) :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    have h10 : (180 / 49 * z * (1 - 6 / 7 * z)) * q ≤ (w * (1 - 114 / 49 * z)) * q := by
      nlinarith
    exact le_of_mul_le_mul_right h10 hq0

/-- `T < .394` for one target direction (`main.tex` lines 2842–2843). -/
theorem fraction_scalar {E C T : ℝ} (hE : 6 ≤ E) (hC : 0 ≤ C) (hT : T ≤ 1 / 2)
    (h : 1 < 7 * T → C < 1 ∧ ((7 * T - 1) / 6) ^ 2
      * (0.794 * E / (5 / 6 - 5 / 6 * C) + 3.08 / (5 / 6 - 5 / 6 * T)) ≤ 1) : T < 0.394 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hC1, h1⟩ := h (by norm_num at hcon ⊢; linarith)
  have h2 : (5.7168 : ℝ) ≤ 0.794 * E / (5 / 6 - 5 / 6 * C) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have h3 : (6.099 : ℝ) ≤ 3.08 / (5 / 6 - 5 / 6 * T) := by
    rw [le_div_iff₀ (by linarith)]; norm_num at hcon ⊢; linarith
  have h4 : ((7 * 0.394 - 1) / 6 : ℝ) ^ 2 ≤ ((7 * T - 1) / 6) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h5 : ((7 * 0.394 - 1) / 6 : ℝ) ^ 2 * (5.7168 + 6.099) ≤ ((7 * T - 1) / 6) ^ 2
      * (0.794 * E / (5 / 6 - 5 / 6 * C) + 3.08 / (5 / 6 - 5 / 6 * T)) :=
    mul_le_mul h4 (by linarith) (by norm_num) (by positivity)
  norm_num at h5 h1
  linarith

/-- The first prefix bound (`main.tex` lines 2864–2866): `l ≥ .2943 E` is impossible. -/
theorem prefix_one_scalar {E l w C s : ℝ} (hE : 6 ≤ E) (hC : l / 7 ≤ C)
    (hT : w / E ≤ 1 / 2) (hs0 : 0 ≤ s) (hs1 : s < 1) (hs : s ^ 2 = 72 / 49 * (l / E))
    (hw : 35 / 144 * s ^ 4 ≤ w / E * (1 - s) ^ 2)
    (h : 1 < 7 * (w / E) → C < 1 ∧ ((7 * (w / E) - 1) / 6) ^ 2
      * (0.794 * E / (5 / 6 - 5 / 6 * C) + 3.08 / (5 / 6 - 5 / 6 * (w / E))) ≤ 1) :
    l < 0.2943 * E := by
  by_contra hcon
  push Not at hcon
  have hE0 : 0 < E := by linarith
  set T := w / E with hTdef
  have h0 : (0.2943 : ℝ) ≤ l / E := by rw [le_div_iff₀ hE0]; exact hcon
  have h1 : (0.6576 : ℝ) ≤ s := by
    refine le_of_sq_le_sq ?_ hs0
    rw [hs]; norm_num at h0 ⊢; linarith
  -- `T ≥ .387`
  have h2 : (0.387 : ℝ) ≤ T := by
    have h3 : (0.6576 : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    have h4 : (1 - s) ^ 2 ≤ (1 - 0.6576 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h5 : 0 < (1 - s) ^ 2 := by have : 0 < 1 - s := by linarith
                                    positivity
    by_contra h6
    push Not at h6
    have h7 : T * (1 - s) ^ 2 ≤ 0.387 * (1 - 0.6576 : ℝ) ^ 2 := by
      calc T * (1 - s) ^ 2 ≤ 0.387 * (1 - s) ^ 2 := mul_le_mul_of_nonneg_right h6.le h5.le
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by norm_num)
    norm_num at h3 h7
    linarith
  obtain ⟨hC1, h3⟩ := h (by norm_num at h2 ⊢; linarith)
  have hC2 : (0.252 : ℝ) ≤ C := by norm_num at hcon ⊢; linarith
  have h4 : (7.64 : ℝ) ≤ 0.794 * E / (5 / 6 - 5 / 6 * C) := by
    rw [le_div_iff₀ (by linarith)]; norm_num at hC2 ⊢; linarith
  have h5 : (6 : ℝ) ≤ 3.08 / (5 / 6 - 5 / 6 * T) := by
    rw [le_div_iff₀ (by linarith)]; norm_num at h2 ⊢; linarith
  have h6 : ((7 * 0.387 - 1) / 6 : ℝ) ^ 2 ≤ ((7 * T - 1) / 6) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h7 : ((7 * 0.387 - 1) / 6 : ℝ) ^ 2 * (7.64 + 6) ≤ ((7 * T - 1) / 6) ^ 2
      * (0.794 * E / (5 / 6 - 5 / 6 * C) + 3.08 / (5 / 6 - 5 / 6 * T)) :=
    mul_le_mul h6 (by linarith) (by norm_num) (by positivity)
  norm_num at h7 h3
  linarith

/-- A tangent line for the bound minimized over `E`, at `l / E = .275`. -/
theorem tangent_minimized {s ω : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (h : 35 / 144 * s ^ 4 ≤ ω * (1 - s) ^ 2) :
    -0.8205 + 4.07 * (49 / 72 * s ^ 2) ≤ ω := by
  have h1 : 0 < (1 - s) ^ 2 := by have : 0 < 1 - s := by linarith
                                  positivity
  have h2 : (-0.8205 + 4.07 * (49 / 72 * s ^ 2)) * (1 - s) ^ 2 ≤ 35 / 144 * s ^ 4 := by
    have a1 := mul_nonneg hs0 (sq_nonneg (s - 0.6357))
    have a2 := mul_nonneg (sub_nonneg.2 hs1.le) (sq_nonneg (s - 0.6357))
    have a3 := mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1.le)) (sq_nonneg (s - 0.6357))
    norm_num at a1 a2 a3 ⊢
    nlinarith
  exact le_of_mul_le_mul_right (h2.trans h) h1

/-- A tangent line for the bound at `E = 6`, at `l / E = .275`. -/
theorem tangent_six {z w : ℝ} (hz : 0 < 1 - 114 / 49 * z)
    (h : 180 / 49 * z * (1 - 6 / 7 * z) ≤ w * (1 - 114 / 49 * z)) :
    -3.137 + 19.2 * z ≤ w := by
  have h2 : (-3.137 + 19.2 * z) * (1 - 114 / 49 * z) ≤ 180 / 49 * z * (1 - 6 / 7 * z) := by
    norm_num
    nlinarith [sq_nonneg (z - 0.275)]
  exact le_of_mul_le_mul_right (h2.trans h) hz

/-- The second prefix bound (`main.tex` lines 2867–2872): `l₁ + l₂ ≥ .55 E` is impossible. -/
theorem prefix_two_scalar {E C T y : ℝ} (hE : 6 ≤ E) (hy : 0.55 ≤ y) (hC : E * y / 7 ≤ C)
    (hC1 : 0 < 4 / 3 - 1 / 2 * C) (hT1 : T ≤ 1) (hT : 2 * (-0.8205) + 4.07 * y ≤ T)
    (hTE : 2 * (-3.137) + 19.2 * y ≤ T * E)
    (h : ((7 * T - 2) / 6) ^ 2
      * (0.794 * E / (4 / 3 - 1 / 2 * C) + 3.08 / (4 / 3 - 1 / 2 * T)) ≤ 1) : False := by
  have hT2 : (0.597 : ℝ) ≤ T := by norm_num at hy hT ⊢; linarith
  have hTE2 : (4.28 : ℝ) ≤ T * E := by norm_num at hy hTE ⊢; linarith
  have h5 : (2.976 : ℝ) ≤ 3.08 / (4 / 3 - 1 / 2 * T) := by
    rw [le_div_iff₀ (by linarith)]; norm_num at hT2 ⊢; linarith
  -- a lower bound for the bracket bounds `T` from above
  have key : ∀ c : ℝ, c ≤ 0.794 * E / (4 / 3 - 1 / 2 * C) → ∀ T₀ : ℝ, 2 < 7 * T₀ →
      1 < ((7 * T₀ - 2) / 6) ^ 2 * (c + 2.976) → 0 < c → T < T₀ := by
    intro c hc T₀ hT₀ hlt hc0
    by_contra h6
    push Not at h6
    have h7 : ((7 * T₀ - 2) / 6) ^ 2 ≤ ((7 * T - 2) / 6) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h8 : ((7 * T₀ - 2) / 6) ^ 2 * (c + 2.976) ≤ ((7 * T - 2) / 6) ^ 2
        * (0.794 * E / (4 / 3 - 1 / 2 * C) + 3.08 / (4 / 3 - 1 / 2 * T)) :=
      mul_le_mul h7 (by linarith) (by norm_num at hc0 ⊢; linarith) (by positivity)
    linarith
  have hC2 : 6 * 0.55 / 7 ≤ C := by
    refine le_trans ?_ hC
    have : 6 * (0.55 : ℝ) ≤ E * y := mul_le_mul hE hy (by norm_num) (by linarith)
    linarith
  have h6 : T < 0.61 := by
    refine key 4.33 ?_ 0.61 (by norm_num) (by norm_num) (by norm_num)
    rw [le_div_iff₀ hC1]; norm_num at hC2 ⊢; linarith
  have hE7 : 7 < E := by
    by_contra h7
    push Not at h7
    have : T * E ≤ 0.61 * 7 := mul_le_mul h6.le h7 (by linarith) (by norm_num)
    norm_num at this hTE2
    linarith
  have hC3 : 7 * 0.55 / 7 ≤ C := by
    refine le_trans ?_ hC
    have : 7 * (0.55 : ℝ) ≤ E * y := mul_le_mul hE7.le hy (by norm_num) (by linarith)
    linarith
  have h7 : T < 0.597 := by
    refine key 5.05 ?_ 0.597 (by norm_num) (by norm_num) (by norm_num)
    rw [le_div_iff₀ hC1]; norm_num at hC3 ⊢; linarith
  linarith

end HarmonicMap
