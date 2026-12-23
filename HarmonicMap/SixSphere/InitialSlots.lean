module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# II.1.3: weights in place of the majorization

`main.tex` lines 1080–1106. The paper minimizes a symmetric concave function on the decreasing
vectors with two prefix bounds, through the convex hull of the permutations of the extreme vector.
Here weights `w ∈ [0, 1]⁷` of sum `3` are chosen for each vector so that `∑ √(w_i l_i)` is at least
its value at the extreme vector.
-/

@[expose] public section

namespace HarmonicMap

/-- Three square roots under two prefix bounds: if `y₁ ≤ v₁`, `y₁ + y₂ ≤ v₁ + v₂` and the sums of
three are equal, both decreasing, then `∑ √v_i ≤ ∑ √y_i`. -/
theorem sum_three_sqrt_le {y₁ y₂ y₃ v₁ v₂ v₃ : ℝ} (hy3 : 0 ≤ y₃) (hy : y₃ ≤ y₂) (hy' : y₂ ≤ y₁)
    (hv3 : 0 ≤ v₃) (hv : v₃ ≤ v₂) (hv' : v₂ ≤ v₁) (h1 : y₁ ≤ v₁) (h2 : y₁ + y₂ ≤ v₁ + v₂)
    (h3 : y₁ + y₂ + y₃ = v₁ + v₂ + v₃) : √v₁ + √v₂ + √v₃ ≤ √y₁ + √y₂ + √y₃ := by
  have hy2 := hy3.trans hy
  have hy1 := hy2.trans hy'
  have hv2 := hv3.trans hv
  have hv1 := hv2.trans hv'
  have ey1 := Real.mul_self_sqrt hy1
  have ey2 := Real.mul_self_sqrt hy2
  have ey3 := Real.mul_self_sqrt hy3
  have ev1 := Real.mul_self_sqrt hv1
  have ev2 := Real.mul_self_sqrt hv2
  have ev3 := Real.mul_self_sqrt hv3
  have sy1 := Real.sqrt_nonneg y₁
  have sy3 := Real.sqrt_nonneg y₃
  have sv3 := Real.sqrt_nonneg v₃
  have oy := Real.sqrt_le_sqrt hy
  have oy' := Real.sqrt_le_sqrt hy'
  have ov := Real.sqrt_le_sqrt hv
  have ov' := Real.sqrt_le_sqrt hv'
  have o1 := Real.sqrt_le_sqrt h1
  set a₁ := √y₁
  set a₂ := √y₂
  set a₃ := √y₃
  set b₁ := √v₁
  set b₂ := √v₂
  set b₃ := √v₃
  -- secant slopes: `b_i - a_i = (v_i - y_i) / (a_i + b_i)`, then summation by parts
  have k1 : 0 ≤ v₁ - y₁ := sub_nonneg.mpr h1
  have k2 : 0 ≤ (v₁ - y₁) + (v₂ - y₂) := by linarith
  by_contra hlt
  rw [not_le] at hlt
  rcases (add_nonneg sy3 sv3).eq_or_lt with hs3 | hs3
  · have a0 : a₃ = 0 := by linarith
    have b0 : b₃ = 0 := by linarith
    have y0 : y₃ = 0 := by rw [← ey3, a0, zero_mul]
    have v0 : v₃ = 0 := by rw [← ev3, b0, zero_mul]
    have e1 : (b₁ - a₁) * (a₁ + b₁) + (b₂ - a₂) * (a₂ + b₂) = 0 := by linarith
    have hs1 : 0 < a₁ + b₁ := by linarith
    have e2 : (a₂ + b₂) * ((b₁ - a₁) + (b₂ - a₂)) ≤ 0 := by nlinarith
    rcases (by linarith : (0 : ℝ) ≤ a₂ + b₂).eq_or_lt with hs2 | hs2
    · have : b₂ - a₂ = 0 := by linarith
      nlinarith
    · nlinarith
  · have hs2 : 0 < a₂ + b₂ := by linarith
    have hs1 : 0 < a₁ + b₁ := by linarith
    have e1 : (a₁ + b₁) * (a₂ + b₂) * (a₃ + b₃) * (b₁ + b₂ + b₃ - (a₁ + a₂ + a₃))
        = (v₁ - y₁) * ((a₃ + b₃) * ((a₂ + b₂) - (a₁ + b₁)))
          + ((v₁ - y₁) + (v₂ - y₂)) * ((a₁ + b₁) * ((a₃ + b₃) - (a₂ + b₂))) := by
      have f3 : v₃ - y₃ = -((v₁ - y₁) + (v₂ - y₂)) := by linarith
      have g1 : v₁ - y₁ = (b₁ - a₁) * (a₁ + b₁) := by linarith
      have g2 : v₂ - y₂ = (b₂ - a₂) * (a₂ + b₂) := by linarith
      have g3 : (b₃ - a₃) * (a₃ + b₃) = -((b₁ - a₁) * (a₁ + b₁) + (b₂ - a₂) * (a₂ + b₂)) := by
        linarith
      rw [g1, g2]
      linear_combination ((a₁ + b₁) * (a₂ + b₂)) * g3
    have e2 : 0 < (a₁ + b₁) * (a₂ + b₂) * (a₃ + b₃) * (b₁ + b₂ + b₃ - (a₁ + a₂ + a₃)) :=
      mul_pos (mul_pos (mul_pos hs1 hs2) hs3) (by linarith)
    have e3 : (v₁ - y₁) * ((a₃ + b₃) * ((a₂ + b₂) - (a₁ + b₁))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos k1 (mul_nonpos_of_nonneg_of_nonpos hs3.le (by linarith))
    have e4 : ((v₁ - y₁) + (v₂ - y₂)) * ((a₁ + b₁) * ((a₃ + b₃) - (a₂ + b₂))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos k2 (mul_nonpos_of_nonneg_of_nonpos hs1.le (by linarith))
    linarith

/-- `√((m x / D) x) = x √(m / D)`. -/
theorem sqrt_div_mul_self {m x D : ℝ} (hx : 0 ≤ x) : √(m * x / D * x) = x * √(m / D) := by
  rw [show m * x / D * x = x ^ 2 * (m / D) by ring, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx]

/-- `D √(m / D) = m √(D / m)`. -/
theorem mul_sqrt_div {m D : ℝ} (hm : 0 < m) (hD : 0 < D) : D * √(m / D) = m * √(D / m) := by
  have h1 : 0 ≤ D * √(m / D) := by positivity
  have h2 : 0 ≤ m * √(D / m) := by positivity
  refine (sq_eq_sq₀ h1 h2).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- **The weights that replace the majorization** (`main.tex` lines 1088–1096): for a decreasing
`l ≥ 0` of sum `t` with `l_1 ≤ p` and `l_1 + l_2 ≤ q`, some weights `0 ≤ w_i ≤ 1` of sum `3` give
`∑ √(w_i l_i) ≥ √p + √(q - p) + √(t - q)`. -/
theorem exists_slot_weights {l : Fin 7 → ℝ} (hl : Antitone l) (h0 : ∀ i, 0 ≤ l i) {t p q : ℝ}
    (ht : ∑ i, l i = t) (h1 : l 0 ≤ p) (h2 : l 0 + l 1 ≤ q) (hpq : q - p ≤ p)
    (hq : t - q ≤ q - p) (hqt : q ≤ t) :
    ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ ∑ i, w i = 3 ∧
      √p + √(q - p) + √(t - q) ≤ ∑ i, √(w i * l i) := by
  have o : ∀ i, l i ≤ l 0 := fun i => hl (Fin.zero_le i)
  have o' : ∀ i, i ≠ 0 → l i ≤ l 1 := fun i hi => hl (Fin.one_le_of_ne_zero hi)
  have ht' := ht
  rw [Fin.sum_univ_seven] at ht'
  have g0 := h0 0
  have g1 := h0 1
  have g2 := h0 2
  have g3 := h0 3
  have g4 := h0 4
  have g5 := h0 5
  have g6 := h0 6
  have ht0 : 0 ≤ t := by linarith
  -- three slots `y₁ ≥ y₂ ≥ y₃` of sum `t` under the same bounds
  have slot : ∀ y₁ y₂ y₃ : ℝ, 0 ≤ y₃ → y₃ ≤ y₂ → y₂ ≤ y₁ → y₁ ≤ p → y₁ + y₂ ≤ q →
      y₁ + y₂ + y₃ = t → √p + √(q - p) + √(t - q) ≤ √y₁ + √y₂ + √y₃ :=
    fun y₁ y₂ y₃ a1 a2 a3 a4 a5 a6 => sum_three_sqrt_le a1 a2 a3 (by linarith) hq hpq a4
      (by linarith) (by linarith)
  by_cases hA : l 0 ≤ t / 3
  · rcases ht0.eq_or_lt with ht1 | ht1
    · -- `t = 0`
      refine ⟨![1, 1, 1, 0, 0, 0, 0], ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp
      · intro i; fin_cases i <;> simp
      · simp [Fin.sum_univ_seven]; norm_num
      · refine (slot 0 0 0 le_rfl le_rfl le_rfl (by linarith) (by linarith) (by linarith)).trans ?_
        simp only [Real.sqrt_zero, add_zero]
        exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    · refine ⟨fun i => 3 * l i / t, fun i => by have := h0 i; positivity, fun i => ?_, ?_, ?_⟩
      · rw [div_le_one ht1]; linarith [o i]
      · rw [← Finset.sum_div, ← Finset.mul_sum, ht]; field_simp
      · simp only [fun i => sqrt_div_mul_self (m := 3) (D := t) (h0 i)]
        rw [← Finset.sum_mul, ht, mul_sqrt_div (by norm_num) ht1]
        refine (slot (t / 3) (t / 3) (t / 3) (by positivity) le_rfl le_rfl (by linarith)
          (by linarith) (by ring)).trans (le_of_eq (by ring))
  · rw [not_le] at hA
    by_cases hB : l 1 ≤ (t - l 0) / 2
    · rcases (by linarith : 0 ≤ t - l 0).eq_or_lt with hD | hD
      · -- only the first entry
        refine ⟨![1, 1, 1, 0, 0, 0, 0], ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp
        · intro i; fin_cases i <;> simp
        · simp [Fin.sum_univ_seven]; norm_num
        · refine (slot (l 0) 0 0 le_rfl le_rfl g0 h1 (by linarith) (by linarith)).trans ?_
          rw [Fin.sum_univ_seven]
          simp only [Matrix.cons_val_zero, one_mul, Real.sqrt_zero, add_zero]
          have := Real.sqrt_nonneg
          linarith [this (![1, 1, 1, 0, 0, 0, 0] 1 * l 1), this (![1, 1, 1, 0, 0, 0, 0] 2 * l 2),
            this (![1, 1, 1, 0, 0, 0, 0] 3 * l 3), this (![1, 1, 1, 0, 0, 0, 0] 4 * l 4),
            this (![1, 1, 1, 0, 0, 0, 0] 5 * l 5), this (![1, 1, 1, 0, 0, 0, 0] 6 * l 6)]
      · refine ⟨fun i => if i = 0 then 1 else 2 * l i / (t - l 0), fun i => ?_, fun i => ?_, ?_, ?_⟩
        · by_cases hi : i = 0
          · simp [hi]
          · simp only [hi, ite_false]; have := h0 i; positivity
        · by_cases hi : i = 0
          · simp [hi]
          · simp only [hi, ite_false]; rw [div_le_one hD]; linarith [o' i hi]
        · rw [Fin.sum_univ_seven]
          simp only [Fin.reduceEq, ite_true, ite_false]
          field_simp
          linarith
        · rw [Fin.sum_univ_seven]
          simp only [Fin.reduceEq, ite_true, ite_false, one_mul, sqrt_div_mul_self g1,
            sqrt_div_mul_self g2, sqrt_div_mul_self g3, sqrt_div_mul_self g4, sqrt_div_mul_self g5,
            sqrt_div_mul_self g6]
          have e := mul_sqrt_div (m := 2) (by norm_num) hD
          refine (slot (l 0) ((t - l 0) / 2) ((t - l 0) / 2) (by positivity) le_rfl (by linarith) h1
            (by linarith) (by ring)).trans (le_of_eq ?_)
          have e2 : l 1 + l 2 + l 3 + l 4 + l 5 + l 6 = t - l 0 := by linarith
          rw [← e2] at e ⊢
          linarith
    · rw [not_le] at hB
      rcases (by linarith : 0 ≤ t - l 0 - l 1).eq_or_lt with hD | hD
      · refine ⟨![1, 1, 1, 0, 0, 0, 0], ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp
        · intro i; fin_cases i <;> simp
        · simp [Fin.sum_univ_seven]; norm_num
        · refine (slot (l 0) (l 1) 0 le_rfl g1 (o 1) h1 h2 (by linarith)).trans ?_
          rw [Fin.sum_univ_seven]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Real.sqrt_zero, add_zero]
          have := Real.sqrt_nonneg
          linarith [this (![1, 1, 1, 0, 0, 0, 0] 2 * l 2),
            this (![1, 1, 1, 0, 0, 0, 0] 3 * l 3), this (![1, 1, 1, 0, 0, 0, 0] 4 * l 4),
            this (![1, 1, 1, 0, 0, 0, 0] 5 * l 5), this (![1, 1, 1, 0, 0, 0, 0] 6 * l 6)]
      · refine ⟨fun i => if i = 0 then 1 else if i = 1 then 1 else 1 * l i / (t - l 0 - l 1),
          fun i => ?_, fun i => ?_, ?_, ?_⟩
        · by_cases hi : i = 0
          · simp [hi]
          · by_cases hi' : i = 1
            · simp [hi']
            · simp only [hi, hi', ite_false]; have := h0 i; positivity
        · fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceEq, Fin.zero_eta, Fin.mk_one,
            ite_true, ite_false, le_refl] <;> rw [div_le_one hD] <;> linarith
        · rw [Fin.sum_univ_seven]
          simp only [Fin.reduceEq, ite_true, ite_false]
          field_simp
          linarith
        · rw [Fin.sum_univ_seven]
          simp only [Fin.reduceEq, ite_true, ite_false, one_mul]
          have e : ∀ x, 0 ≤ x → √(x / (t - l 0 - l 1) * x) = x * √(1 / (t - l 0 - l 1)) :=
            fun x hx => by
              have := sqrt_div_mul_self (m := 1) (D := t - l 0 - l 1) hx
              rwa [one_mul] at this
          rw [e _ g2, e _ g3, e _ g4, e _ g5, e _ g6]
          have e1 := mul_sqrt_div (m := 1) (by norm_num) hD
          rw [one_mul, div_one] at e1
          refine (slot (l 0) (l 1) (t - l 0 - l 1) hD.le (by linarith) (o 1) h1 h2 (by ring)).trans
            (le_of_eq ?_)
          rw [← e1]
          have e2 : t - l 0 - l 1 = l 2 + l 3 + l 4 + l 5 + l 6 := by linarith
          have e3 : (t - l 0 - l 1) * √(1 / (t - l 0 - l 1))
              = (l 2 + l 3 + l 4 + l 5 + l 6) * √(1 / (t - l 0 - l 1)) := by rw [← e2]
          rw [e3]; ring

end HarmonicMap
