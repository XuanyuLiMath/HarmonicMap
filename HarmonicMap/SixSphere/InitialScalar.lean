module

public import HarmonicMap.SixSphere.InitialComparison

/-!
# II.1.3: the exclusion of `r ≥ 4/3`

`main.tex` lines 1064–1200, as a statement about finitely many real numbers: first for the
variables divided by `c = 1 - |ū|²` (`initial_exclusion`), then before the division
(`exclusion_of_unnormalized`).
-/

@[expose] public section

namespace HarmonicMap

/-- `∑ w_i f_i ≤ ∑ f_i` for `0 ≤ f_i` and `w_i ≤ 1`. -/
theorem sum_weight_le {w f : Fin 7 → ℝ} (hw : ∀ i, w i ≤ 1) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, w i * f i ≤ ∑ i, f i :=
  Finset.sum_le_sum fun i _ => by nlinarith [hw i, hf i]

/-- The Cauchy step: `(∑ √(w_i s_i))² ≤ (∑ s_i / D_i) (∑ w_i D_i)`, where `s_i = 0` if `D_i = 0`. -/
theorem sq_sum_sqrt_le {w s D : Fin 7 → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i)
    (hD : ∀ i, 0 ≤ D i) (hsD : ∀ i, D i = 0 → s i = 0) :
    (∑ i, √(w i * s i)) ^ 2 ≤ (∑ i, s i / D i) * ∑ i, w i * D i := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => div_nonneg (hs i) (hD i))
    (fun i _ => mul_nonneg (hw i) (hD i)) fun i _ => le_of_eq ?_
  rw [Real.sq_sqrt (mul_nonneg (hw i) (hs i))]
  by_cases h : D i = 0
  · rw [hsD i h, h]; simp
  · field_simp

/-- Linearity of a weighted sum of five terms. -/
theorem sum_weight_split (w s G m C : Fin 7 → ℝ) (a b c d : ℝ) :
    ∑ i, w i * (a + b * s i + (G i + c * m i + d * C i))
      = a * (∑ i, w i) + b * (∑ i, w i * s i) + (∑ i, w i * G i) + c * (∑ i, w i * m i)
        + d * ∑ i, w i * C i := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- (E.7) with the enlarged denominators and the weights (`main.tex` lines 1173–1191), for the
scaled vector `τ σ` of sum `t` and a lower bound `L` of `(∑ √(w_i τ σ_i))²`.
The case `j = 0` gives the second comparison in (19) of III.1.3. -/
theorem second_comparison_upper_of_nonneg {j x μ g a t τ L : ℝ} {σ G m R X w : Fin 7 → ℝ}
    (hj1 : 0 ≤ j)
    (hx0 : 0 ≤ x) (hμ0 : 0 ≤ μ) (hg0 : 0 ≤ g) (ht : t = 35 / 6 - 7 / 8 * x) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1) (hσ0 : ∀ i, 0 ≤ σ i) (hsum : ∑ i, τ * σ i = t) (hG0 : ∀ i, 0 ≤ G i)
    (hm0 : ∀ i, 0 ≤ m i) (hR0 : ∀ i, 0 ≤ R i) (hX0 : ∀ i, 0 ≤ X i) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∀ i, w i ≤ 1) (w3 : ∑ i, w i = 3) (hL : L ≤ (∑ i, √(w i * (τ * σ i))) ^ 2)
    (hm : ∑ i, m i ≤ μ)
    (hC0 : ∀ i, 0 ≤ 1 / 4 - (4 / 3 + x) + 47 / 28 * σ i + 35.75 * R i + 3 * X i)
    (hC : ∑ i, (1 / 4 - (4 / 3 + x) + 47 / 28 * σ i + 35.75 * R i + 3 * X i)
      ≤ 13.5 + j / 4 - (4 + j) * (4 / 3 + x))
    (h7 : (∑ i, σ i / ((5.5 + 0.75 * j) * (1 + μ) + (1 + 2 * j / 7) * σ i + G i + (5 + j) * m i
        + (9 + 3 * j) * R i + 0.1 * (2 + j) * X i))
        * (((22.5 + 0.25 * j) / 7) ^ 2 * (1 + μ) + (2 + j) / 7 * g) ≤ g)
    (ha : ∑ i, w i * G i ≤ a * (22 / 3 + x)) :
    L * (((22.5 + 0.25 * j) / 7) ^ 2 * (1 + μ) + (2 + j) / 7 * g)
      ≤ g * secondBracket j x μ a := by
  have hσ' : ∀ i, 0 ≤ τ * σ i := fun i => mul_nonneg hτ0.le (hσ0 i)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (9 + 3 * j) / 35.75 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = 1 + 2 * j / 7 - 47 / 28 * κ := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = (5.5 + 0.75 * j) * (1 + μ) + κ * (13 / 12 + x) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hη0 : 0 < η := by rw [hη, hκ]; norm_num; linarith
  have hα0 : 0 < α := by rw [hα]; positivity
  let C : Fin 7 → ℝ := fun i =>
    1 / 4 - (4 / 3 + x) + 47 / 28 * σ i + 35.75 * R i + 3 * X i
  let H : Fin 7 → ℝ := fun i => G i + (5 + j) * m i + κ * C i
  let D : Fin 7 → ℝ := fun i => α + η * (τ * σ i) + H i
  let M : Fin 7 → ℝ := fun i => (5.5 + 0.75 * j) * (1 + μ) + (1 + 2 * j / 7) * σ i + G i
    + (5 + j) * m i + (9 + 3 * j) * R i + 0.1 * (2 + j) * X i
  have hH0 : ∀ i, 0 ≤ H i := fun i =>
    add_nonneg (add_nonneg (hG0 i) (mul_nonneg (by linarith) (hm0 i)))
      (mul_nonneg hκ0.le (hC0 i))
  have hD0 : ∀ i, 0 < D i := fun i =>
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hα0 (mul_nonneg hη0.le (hσ' i))) (hH0 i)
  have hM0 : ∀ i, 0 < M i := fun i => by
    have e1 := hσ0 i
    have e2 := hG0 i
    have e3 := hm0 i
    have e4 := hR0 i
    have e5 := hX0 i
    simp only [M]
    positivity
  -- the enlarged denominator
  have hMD : ∀ i, M i ≤ α + η * σ i + H i := fun i => by
    have e : α + η * σ i + H i = M i + (3 * κ - 0.1 * (2 + j)) * X i := by
      simp only [H, C, M, hα, hη, hκ]; ring
    have e' : 0 ≤ (3 * κ - 0.1 * (2 + j)) * X i :=
      mul_nonneg (by rw [hκ]; norm_num; linarith) (hX0 i)
    linarith
  have hterm : ∀ i, τ * σ i / D i ≤ σ i / M i := fun i => by
    rw [div_le_div_iff₀ (hD0 i) (hM0 i)]
    have e1 := mul_le_mul_of_nonneg_left (hMD i) hτ0.le
    have e2 := mul_le_mul_of_nonneg_right hτ1 (add_nonneg hα0.le (hH0 i))
    have e3 : τ * M i ≤ D i := by simp only [D]; linarith
    calc τ * σ i * M i = σ i * (τ * M i) := by ring
      _ ≤ σ i * D i := mul_le_mul_of_nonneg_left e3 (hσ0 i)
  have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hCS := sq_sum_sqrt_le w0 hσ' (fun i => (hD0 i).le) fun i h => absurd h (hD0 i).ne'
  have hwD : ∑ i, w i * D i ≤ secondBracket j x μ a := by
    have e1 : ∑ i, w i * D i = α * (∑ i, w i) + η * (∑ i, w i * (τ * σ i)) + (∑ i, w i * G i)
        + (5 + j) * (∑ i, w i * m i) + κ * ∑ i, w i * C i :=
      sum_weight_split w (fun i => τ * σ i) G m C α η (5 + j) κ
    have e2 := sum_weight_le w1 hσ'
    have e3 := (sum_weight_le w1 hm0).trans hm
    have e4 : ∑ i, w i * C i ≤ 13.5 + j / 4 - (4 + j) * (4 / 3 + x) :=
      (sum_weight_le w1 hC0).trans hC
    rw [hsum] at e2
    have e5 := mul_le_mul_of_nonneg_left e2 hη0.le
    have e6 := mul_le_mul_of_nonneg_left e3 (by linarith : 0 ≤ 5 + j)
    have e7 := mul_le_mul_of_nonneg_left e4 hκ0.le
    rw [e1, w3]
    simp only [secondBracket, ← hκ, ← hη, ← hα, ← ht]
    linarith
  have hN0 : 0 ≤ ∑ i, w i * D i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (w0 i) (hD0 i).le
  have hK0 : 0 ≤ ((22.5 + 0.25 * j) / 7) ^ 2 * (1 + μ) + (2 + j) / 7 * g := by positivity
  calc _ ≤ ((∑ i, σ i / M i) * ∑ i, w i * D i)
        * (((22.5 + 0.25 * j) / 7) ^ 2 * (1 + μ) + (2 + j) / 7 * g) :=
        mul_le_mul_of_nonneg_right
          ((hL.trans hCS).trans (mul_le_mul_of_nonneg_right hS hN0)) hK0
    _ = ((∑ i, σ i / M i) * (((22.5 + 0.25 * j) / 7) ^ 2 * (1 + μ) + (2 + j) / 7 * g))
        * ∑ i, w i * D i := by ring
    _ ≤ g * ∑ i, w i * D i := mul_le_mul_of_nonneg_right h7 hN0
    _ ≤ g * secondBracket j x μ a := mul_le_mul_of_nonneg_left hwD hg0

/-- The second comparison in II.1.3, with a lower bound `L` on the sum of roots. -/
theorem second_comparison_upper {j x μ g a t τ L : ℝ} {σ G m R X w : Fin 7 → ℝ} (hj1 : 1 ≤ j)
    (hx0 : 0 ≤ x) (hμ0 : 0 ≤ μ) (hg0 : 0 ≤ g) (ht : t = 35 / 6 - 7 / 8 * x) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1) (hσ0 : ∀ i, 0 ≤ σ i) (hsum : ∑ i, τ * σ i = t) (hG0 : ∀ i, 0 ≤ G i)
    (hm0 : ∀ i, 0 ≤ m i) (hR0 : ∀ i, 0 ≤ R i) (hX0 : ∀ i, 0 ≤ X i) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∀ i, w i ≤ 1) (w3 : ∑ i, w i = 3) (hL : L ^ 2 ≤ (∑ i, √(w i * (τ * σ i))) ^ 2)
    (hm : ∑ i, m i ≤ μ)
    (hC0 : ∀ i, 0 ≤ 1 / 4 - (4 / 3 + x) + 47 / 28 * σ i + 35.75 * R i + 3 * X i)
    (hC : ∑ i, (1 / 4 - (4 / 3 + x) + 47 / 28 * σ i + 35.75 * R i + 3 * X i)
      ≤ 13.5 + j / 4 - (4 + j) * (4 / 3 + x))
    (h7 : (∑ i, σ i / ((5.5 + 0.75 * j) * (1 + μ) + (1 + 2 * j / 7) * σ i + G i + (5 + j) * m i
        + (9 + 3 * j) * R i + 0.1 * (2 + j) * X i))
        * (((22.5 + 0.25 * j) / 7) ^ 2 * (1 + μ) + (2 + j) / 7 * g) ≤ g)
    (ha : ∑ i, w i * G i ≤ a * (22 / 3 + x)) :
    L ^ 2 * (((22.5 + 0.25 * j) / 7) ^ 2 * (1 + μ) + (2 + j) / 7 * g)
      ≤ g * secondBracket j x μ a :=
  second_comparison_upper_of_nonneg (by linarith : 0 ≤ j) hx0 hμ0 hg0 ht hτ0 hτ1 hσ0 hsum
    hG0 hm0 hR0 hX0 w0 w1 w3 hL hm hC0 hC h7 ha

/-- (E.5) is impossible for `k = 7`, `μ = 1/20 + y ≥ 1/20` (`main.tex` lines 1064–1130). -/
theorem first_comparison_false {x y τ : ℝ} {σ G w : Fin 7 → ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 17 / 12)
    (hy0 : 0 ≤ y) (hσ0 : ∀ i, 0 ≤ σ i) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hG0 : ∀ i, 0 ≤ G i)
    (hG1 : ∀ i, G i = 0 → σ i = 0) (w0 : ∀ i, 0 ≤ w i)
    (hL : (4.1796 - 0.939 * x) ^ 2 ≤ (∑ i, √(w i * (τ * σ i))) ^ 2)
    (hA : ∑ i, w i * G i ≤ (0.817 + 0.35 * y) * (22 / 3 + x))
    (h : 81 / 49 * (1 + (1 / 20 + y)) * ∑ i, σ i / G i
      ≤ 13.75 - 5 * (4 / 3 + x) - 43.75 * (6 - 0.33 * (22 / 3 + x)) * (1 / 20 + y)
        / (1 + 0.33 * (22 / 3 + x) + 7 * (1 / 20 + y))) : False := by
  have hD2 : 0 < 1 + 0.33 * (22 / 3 + x) + 7 * (1 / 20 + y) := by positivity
  have hτσ : ∀ i, τ * σ i ≤ σ i := fun i => by nlinarith [hσ0 i]
  have hCS := sq_sum_sqrt_le w0 (fun i => mul_nonneg hτ0.le (hσ0 i)) hG0 fun i hi => by
    rw [hG1 i hi, mul_zero]
  have hQ : ∑ i, τ * σ i / G i ≤ ∑ i, σ i / G i :=
    Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (hτσ i) (hG0 i)
  have hA0 : 0 ≤ ∑ i, w i * G i := Finset.sum_nonneg fun i _ => mul_nonneg (w0 i) (hG0 i)
  have hQ0 : 0 ≤ ∑ i, σ i / G i := Finset.sum_nonneg fun i _ => div_nonneg (hσ0 i) (hG0 i)
  have e1 := (hL.trans hCS).trans (mul_le_mul_of_nonneg_right hQ hA0)
  generalize ∑ i, σ i / G i = Q at *
  generalize ∑ i, w i * G i = A at *
  have h' := first_comparison_seven hx0 hx1 hy0
  have e7 : (13.75 - 5 * (4 / 3 + x) - 43.75 * (6 - 0.33 * (22 / 3 + x)) * (1 / 20 + y)
        / (1 + 0.33 * (22 / 3 + x) + 7 * (1 / 20 + y))) * ((0.817 + 0.35 * y) * (22 / 3 + x))
        * (1 + 0.33 * (22 / 3 + x) + 7 * (1 / 20 + y))
      = (22 / 3 + x) * (0.817 + 0.35 * y) * ((85 / 12 - 5 * x)
        * (1 + 0.33 * (22 / 3 + x) + 7 * (1 / 20 + y))
          - 43.75 * (6 - 0.33 * (22 / 3 + x)) * (1 / 20 + y)) := by
    field_simp; ring
  rw [← e7] at h'
  have hμ0 : 0 ≤ 81 / 49 * (1 + (1 / 20 + y)) := by positivity
  have hB0 := (mul_nonneg hμ0 hQ0).trans h
  have e2 := mul_le_mul_of_nonneg_left e1 hμ0
  have e3 := mul_le_mul_of_nonneg_right h hA0
  have e4 := mul_le_mul_of_nonneg_left hA hB0
  have e6 := mul_le_mul_of_nonneg_right (e2.trans (((le_of_eq (by ring)).trans e3).trans e4)) hD2.le
  refine absurd (e6.trans_lt h') (not_lt.mpr (le_of_eq ?_))
  ring

/-- Reduction of the total to `t₀ = 7 - 7 r / 8` by a factor `τ ≤ 1`, and weights for the reduced
vector (`main.tex` lines 1080–1106). -/
theorem exists_scaled_weights {x : ℝ} {σ : Fin 7 → ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 17 / 12)
    (hσ : Antitone σ) (hσ0 : ∀ i, 0 ≤ σ i) (hs : 35 / 6 - 7 / 8 * x ≤ ∑ i, σ i)
    (h1 : σ 0 ≤ 0.2943 * (22 / 3 + x)) (h2 : σ 0 + σ 1 ≤ 0.55 * (22 / 3 + x)) :
    ∃ (τ : ℝ) (w : Fin 7 → ℝ), 0 < τ ∧ τ ≤ 1 ∧ ∑ i, τ * σ i = 35 / 6 - 7 / 8 * x ∧
      (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧ ∑ i, w i = 3 ∧
      (4.1796 - 0.939 * x) ^ 2 ≤ (∑ i, √(w i * (τ * σ i))) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = 35 / 6 - 7 / 8 * x := ⟨_, rfl⟩
  rw [← ht] at hs ⊢
  have ht0 : 0 < t := by linarith
  have hS0 : 0 < ∑ i, σ i := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = t / ∑ i, σ i := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one hS0]; exact hs
  have hτσ : ∀ i, τ * σ i ≤ σ i := fun i => by nlinarith [hσ0 i]
  have hσ' : ∀ i, 0 ≤ τ * σ i := fun i => mul_nonneg hτ0.le (hσ0 i)
  have hsum : ∑ i, τ * σ i = t := by rw [← Finset.mul_sum, hτ]; field_simp
  obtain ⟨r1, r2, r3⟩ := root_sum_ge hx0 hx1 rfl ht rfl
  obtain ⟨w, w0, w1, w3, hw⟩ := exists_slot_weights (l := fun i => τ * σ i)
    (fun i i' h => mul_le_mul_of_nonneg_left (hσ h) hτ0.le) hσ' hsum ((hτσ 0).trans h1)
    (le_min (by linarith [hτσ 0, hτσ 1]) (by
      rw [← hsum, Fin.sum_univ_seven]
      linarith [hσ' 2, hσ' 3, hσ' 4, hσ' 5, hσ' 6])) r1 r2 (min_le_right _ _)
  have hL0 : 0 ≤ 4.1796 - 0.939 * x := by linarith
  exact ⟨τ, w, hτ0, hτ1, hsum, w0, w1, w3, pow_le_pow_left₀ hL0 (r3.trans hw) 2⟩

/-- **The numerical exclusion of `r ≥ 4/3`** (`main.tex` lines 1064–1200) in variables divided by
`c`: `h7` is (E.7) before the enlargement of the denominators, and `h5` is (E.5), needed for `k = 7`
only. -/
theorem initial_exclusion {k : ℕ} (hk : 7 ≤ k) {j r μ g : ℝ} {σ G m R X : Fin 7 → ℝ}
    (hj : j = (k : ℝ) - 6) (hr : 4 / 3 ≤ r) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 0.073 * r)
    (hσ : Antitone σ) (hσ0 : ∀ i, 0 ≤ σ i) (hs : 7 - 7 * r / 8 ≤ ∑ i, σ i)
    (h1 : σ 0 ≤ 0.2943 * (6 + r)) (h2 : σ 0 + σ 1 ≤ 0.55 * (6 + r))
    (hG0 : ∀ i, 0 ≤ G i) (hm0 : ∀ i, 0 ≤ m i) (hR0 : ∀ i, 0 ≤ R i) (hX0 : ∀ i, 0 ≤ X i)
    (hG : ∀ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → ∑ i, w i = 3 →
      ((∑ i, w i * G i) - 3 / 7 * (6 + r)) ^ 2 * ((63 + 18 * j) / 81)
        ≤ 50 / 147 * ((355 / 72 + 25 / 27 * j) * ((6 + r) * (1 + μ))
          - (21 + 11 * j) / 81 * (6 + r) ^ 2))
    (hm : ∑ i, m i ≤ μ)
    (hC0 : ∀ i, 0 ≤ 1 / 4 - r + 47 / 28 * σ i + 35.75 * R i + 3 * X i)
    (hC : ∑ i, (1 / 4 - r + 47 / 28 * σ i + 35.75 * R i + 3 * X i)
      ≤ 13.5 + j / 4 - (4 + j) * r)
    (hg : g = 13.5 + j / 4 - (4 + j) * r
      + 6.25 * k * ((4 * k - 4) / (25 * k - 4)) * μ) (hg0 : 0 ≤ g)
    (h7 : (∑ i, σ i / ((5.5 + 0.75 * j) * (1 + μ) + (1 + 2 * j / 7) * σ i + G i + (5 + j) * m i
        + (9 + 3 * j) * R i + 0.1 * (2 + j) * X i))
        * (((22.5 + 0.25 * j) / 7) ^ 2 * (1 + μ) + (2 + j) / 7 * g) ≤ g)
    (hG1 : ∀ i, G i = 0 → σ i = 0)
    (h5 : k = 7 → 81 / 49 * (1 + μ) * ∑ i, σ i / G i
      ≤ 13.75 - 5 * r - 43.75 * (6 - 0.33 * (6 + r)) * μ / (1 + 0.33 * (6 + r) + 7 * μ)) :
    False := by
  have hk' : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hj1 : 1 ≤ j := by linarith
  have hγ : 0 ≤ 13.5 + j / 4 - (4 + j) * r := (Finset.sum_nonneg fun i _ => hC0 i).trans hC
  have hj8 : j < 8 := by nlinarith
  have hk13 : k ≤ 13 := by
    have h : (k : ℝ) < 14 := by linarith
    have h' : k < 14 := by exact_mod_cast h
    omega
  obtain ⟨x, hx⟩ : ∃ x, x = r - 4 / 3 := ⟨_, rfl⟩
  obtain rfl : r = 4 / 3 + x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 17 / 12 := by nlinarith
  have hn : 6 + (4 / 3 + x) = 22 / 3 + x := by ring
  rw [hn] at h1 h2
  obtain ⟨τ, w, hτ0, hτ1, hsum, w0, w1, w3, hL⟩ :=
    exists_scaled_weights hx0 hx1 hσ hσ0 (by linarith) h1 h2
  have hGw := hG w w0 w1 w3
  rw [hn] at hGw
  -- the second comparison
  have second : ∀ a : ℝ, ∑ i, w i * G i ≤ a * (22 / 3 + x) →
      (4.1796 - 0.939 * x) ^ 2 * (((22.5 + 0.25 * j) / 7) ^ 2 * (1 + μ) + (2 + j) / 7 * g)
        ≤ g * secondBracket j x μ a :=
    fun a ha => second_comparison_upper hj1 hx0 hμ0 hg0 rfl hτ0 hτ1 hσ0 hsum hG0 hm0 hR0 hX0
      w0 w1 w3 hL hm hC0 hC h7 ha
  rcases hk.eq_or_lt with hk7 | hk8
  · -- `k = 7`
    have hk7' : (k : ℝ) = 7 := by rw [← hk7]; norm_num
    obtain rfl : j = 1 := by rw [hj, hk7']; norm_num
    rw [hk7'] at hg
    rcases le_total μ (1 / 20) with hμ1 | hμ1
    · have hA := weighted_mass_seven (n := 22 / 3 + x) (by linarith) hμ1 hGw
      exact absurd (second _ hA) (not_le.mpr (second_comparison_seven hx0 hx1 hμ0 hμ1 hg))
    · obtain ⟨y, hy⟩ : ∃ y, y = μ - 1 / 20 := ⟨_, rfl⟩
      obtain rfl : μ = 1 / 20 + y := by linarith
      have hy0 : 0 ≤ y := by linarith
      have hA := weighted_mass_seven' (n := 22 / 3 + x) (by linarith) hy0 hGw
      have h := h5 hk7.symm
      rw [hn] at h
      exact first_comparison_false hx0 hx1 hy0 hσ0 hτ0 hτ1 hG0 hG1 w0 hL hA h
  · -- `k ≥ 8`
    have hj2 : 2 ≤ j := by
      have : (8 : ℝ) ≤ k := by exact_mod_cast hk8
      linarith
    have hA := weighted_mass_ge_eight (n := 22 / 3 + x) hj2 (by linarith) (by linarith) hGw
    have h := second_comparison_ge_eight hk8 hk13 hj hx0 hx1 hγ hμ0 hμ hg
    exact absurd (second _ hA) (not_le.mpr h)

/-- The exclusion of `E ≥ (22/3) c`, `c = 1 - B`, before the division by `c`. -/
theorem exclusion_of_unnormalized {k : ℕ} (hk : 7 ≤ k) {E B s g S : ℝ}
    {l G m R X M : Fin 7 → ℝ} (hB : 0 ≤ B) (hc : 0 < 1 - B) (hr : 4 / 3 ≤ E / (1 - B) - 6)
    (hμ : B / (1 - B) ≤ 0.073 * (E / (1 - B) - 6)) (hanti : Antitone l) (hl : ∀ i, 0 ≤ l i)
    (hls : ∑ i, l i = 7 * s) (hs : 8 * (1 - B - s) ≤ E - 6 * (1 - B)) (h1 : l 0 < 0.2943 * E)
    (h2 : l 0 + l 1 < 0.55 * E) (hG0 : ∀ i, 0 ≤ G i) (hm0 : ∀ i, 0 ≤ m i) (hR0 : ∀ i, 0 ≤ R i)
    (hX0 : ∀ i, 0 ≤ X i)
    (hG : ∀ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → ∑ i, w i = 3 →
      ((∑ i, w i * G i) - 3 / 7 * E) ^ 2 * ((63 + 18 * ((k : ℝ) - 6)) / 81)
        ≤ 50 / 147 * ((355 / 72 + 25 / 27 * ((k : ℝ) - 6)) * E
          - (21 + 11 * ((k : ℝ) - 6)) / 81 * E ^ 2))
    (hm : ∑ i, m i ≤ B)
    (hC0 : ∀ i, 0 ≤ 6.25 * (1 - B) - E + 47 / 28 * l i + 35.75 * R i + 3 * X i)
    (hC : ∑ i, (6.25 * (1 - B) - E + 47 / 28 * l i + 35.75 * R i + 3 * X i)
      ≤ 6.25 * k * (1 - B) - ((k : ℝ) - 2) * E)
    (hg : g = 6.25 * k - ((k : ℝ) - 2) * E - 6.25 * k ^ 2 * B * (21 / (25 * k - 4))) (hg0 : 0 ≤ g)
    (hM : ∀ i, M i = (1 + 0.75 * k) + (2 * k - 5) / 7 * l i + G i + (k - 1) * m i
      + (3 * k - 9) * R i + 0.1 * (k - 4) * X i) (hS : S = ∑ i, l i / M i)
    (h7 : S * (((21 + 0.25 * k) / 7) ^ 2 + (k - 4) / 7 * g) ≤ g) (hG1 : ∀ i, G i = 0 → l i = 0)
    (h5 : k = 7 → 81 / 49 * ∑ i, l i / G i ≤ 6.25 * k - ((k : ℝ) - 2) * E
      - 6.25 * k ^ 2 * B / (1 + (k - 1) * (B + 0.055 * E))) : False := by
  have hk' : (7 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨c, hcB⟩ : ∃ c, c = 1 - B := ⟨_, rfl⟩
  rw [← hcB] at hc hr hμ hs hC0 hC
  obtain ⟨μ, hμB⟩ : ∃ μ, μ = B / c := ⟨_, rfl⟩
  obtain ⟨r, hrE⟩ : ∃ r, r = E / c - 6 := ⟨_, rfl⟩
  have hBμ : B = μ * c := by rw [hμB]; field_simp
  have hEr : E = (6 + r) * c := by rw [hrE]; field_simp; ring
  have hc1 : c * (1 + μ) = 1 := by linarith
  have hci : 1 / c = 1 + μ := by rw [div_eq_iff hc.ne']; linarith
  rw [← hrE] at hr hμ
  rw [← hμB] at hμ
  have hμ0 : 0 ≤ μ := by rw [hμB]; positivity
  have hD : (0 : ℝ) < 25 * k - 4 := by linarith
  have sdiv : ∀ (f : Fin 7 → ℝ), ∑ i, f i / c = (∑ i, f i) / c := fun f => by
    rw [Finset.sum_div]
  have hterm : ∀ i, 1 / 4 - r + 47 / 28 * (l i / c) + 35.75 * (R i / c) + 3 * (X i / c)
      = (6.25 * c - E + 47 / 28 * l i + 35.75 * R i + 3 * X i) / c := fun i => by
    rw [hEr]; field_simp; ring
  have hMc : ∀ i, (5.5 + 0.75 * ((k : ℝ) - 6)) * (1 + μ) + (1 + 2 * ((k : ℝ) - 6) / 7) * (l i / c)
      + G i / c + (5 + ((k : ℝ) - 6)) * (m i / c) + (9 + 3 * ((k : ℝ) - 6)) * (R i / c)
      + 0.1 * (2 + ((k : ℝ) - 6)) * (X i / c) = M i / c := fun i => by
    rw [hM, ← hci]; ring
  refine initial_exclusion (k := k) hk (j := (k : ℝ) - 6) (r := r) (μ := μ) (g := g / c)
    (σ := fun i => l i / c) (G := fun i => G i / c) (m := fun i => m i / c) (R := fun i => R i / c)
    (X := fun i => X i / c) rfl hr hμ0 hμ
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
          * ((63 + 18 * ((k : ℝ) - 6)) / 81) * c ^ 2
        = ((∑ i, w i * G i) - 3 / 7 * E) ^ 2 * ((63 + 18 * ((k : ℝ) - 6)) / 81) := by
      rw [hEr]; field_simp
    have e3 : 50 / 147 * ((355 / 72 + 25 / 27 * ((k : ℝ) - 6)) * ((6 + r) * (1 + μ))
        - (21 + 11 * ((k : ℝ) - 6)) / 81 * (6 + r) ^ 2) * c ^ 2
        = 50 / 147 * ((355 / 72 + 25 / 27 * ((k : ℝ) - 6)) * E
          - (21 + 11 * ((k : ℝ) - 6)) / 81 * E ^ 2) := by
      rw [hEr]
      linear_combination (50 / 147 * (355 / 72 + 25 / 27 * ((k : ℝ) - 6)) * (6 + r) * c) * hc1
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
    have h : 21 / (25 * (k : ℝ) - 4) * k + (4 * k - 4) / (25 * k - 4) = 1 := by
      rw [div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD.ne']; ring
    linear_combination (-6.25 * (k : ℝ)) * hc1 + (-6.25 * (k : ℝ) * μ * c) * h
  · simp only [hMc]
    have e1 : ∑ i, l i / c / (M i / c) = S := by
      rw [hS]
      exact Finset.sum_congr rfl fun i _ => div_div_div_cancel_right₀ hc.ne' _ _
    rw [e1, le_div_iff₀ hc]
    refine le_trans (le_of_eq ?_) h7
    have e2 : g / c * c = g := div_mul_cancel₀ g hc.ne'
    have e3 : (2 + ((k : ℝ) - 6)) / 7 * (g / c) * c = (k - 4) / 7 * g := by
      rw [mul_assoc, e2]; ring
    have e4 : ((22.5 + 0.25 * ((k : ℝ) - 6)) / 7) ^ 2 * (1 + μ) * c
        = ((21 + 0.25 * (k : ℝ)) / 7) ^ 2 := by
      linear_combination (((21 + 0.25 * (k : ℝ)) / 7) ^ 2) * hc1
    rw [mul_assoc, add_mul, e3, e4]
  · intro i hi
    have h := hG1 i (by simpa [hc.ne'] using hi)
    simp [h]
  · intro hk7
    have h := h5 hk7
    have hk7' : (k : ℝ) = 7 := by rw [hk7]; norm_num
    rw [hk7'] at h
    have e1 : ∑ i, l i / c / (G i / c) = ∑ i, l i / G i :=
      Finset.sum_congr rfl fun i _ => div_div_div_cancel_right₀ hc.ne' _ _
    rw [e1]
    have hr0 : 0 ≤ r := by linarith
    have hD2 : 0 < 1 + 0.33 * (6 + r) + 7 * μ := by positivity
    have e2 : 1 + (7 - 1) * (B + 0.055 * E) = c * (1 + 0.33 * (6 + r) + 7 * μ) := by
      rw [hBμ, hEr]; linear_combination (-1 : ℝ) * hc1
    have h8 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + μ)
    refine (le_of_eq (by ring)).trans (h8.trans (le_of_eq ?_))
    rw [e2, hBμ, hEr]
    have e3 : 6.25 * (7 : ℝ) ^ 2 * (μ * c) / (c * (1 + 0.33 * (6 + r) + 7 * μ))
        = 306.25 * μ / (1 + 0.33 * (6 + r) + 7 * μ) := by
      field_simp; norm_num; ring
    have e4 : 43.75 * (6 - 0.33 * (6 + r)) * μ / (1 + 0.33 * (6 + r) + 7 * μ)
        = 306.25 * μ / (1 + 0.33 * (6 + r) + 7 * μ) * (1 + μ) - 43.75 * μ := by
      field_simp; ring
    rw [e3, e4]
    linear_combination (-5 * (6 + r)) * hc1

end HarmonicMap
