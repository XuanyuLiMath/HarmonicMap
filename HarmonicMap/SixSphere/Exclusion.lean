module

public import HarmonicMap.Defs.SixSphereComparison
public import Mathlib.Algebra.Order.Chebyshev

/-!
# II.7: contradiction in the seven-column test

`main.tex` lines 2553–2619. A statement about eight real numbers `x_1, …, x_7, z`. The sum
`T = ∑ x_i p_i²` is bounded with a quadratic majorant of `y² / (1 + y)` on `y ≥ -q`, which is sharp
for one entry `1 - q` and six entries `1 + q / 6`; the interval `.08 ≤ d < .1176` is divided into
three parts.
-/

@[expose] public section

namespace HarmonicMap

/-- `(x_i - 1)² ≤ 6 d` for seven numbers with sum seven. -/
theorem sq_sub_one_le_spread {x : Fin 7 → ℝ} (hsum : ∑ i, x i = 7) (i : Fin 7) :
    (x i - 1) ^ 2 ≤ 6 * spread x := by
  have h1 : ∑ j ∈ Finset.univ.erase i, (x j - 1) = -(x i - 1) := by
    have h := Finset.add_sum_erase Finset.univ (fun j => x j - 1) (Finset.mem_univ i)
    simp only [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h ⊢
    push_cast at h ⊢
    linarith
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := fun j => x j - 1)
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h2
  have h3 := Finset.add_sum_erase Finset.univ (fun j => (x j - 1) ^ 2) (Finset.mem_univ i)
  have h4 : ∑ j, (x j - 1) ^ 2 = 7 * spread x := by rw [spread]; ring
  rw [h4] at h3
  push_cast at h2
  linarith

/-- `T ≤ 7 τ² (α d + γ)` if every `x_i ≥ 1 - q`: the quadratic majorant of `y² / (1 + y)`. -/
theorem correctionMass_le {x : Fin 7 → ℝ} (hsum : ∑ i, x i = 7) (hx : ∀ i, 0 < x i) (τ : ℝ)
    {q α β γ : ℝ} (hq : ∀ i, 1 - q ≤ x i) (hα : 0 ≤ α)
    (h1 : α + β - 1 = 2 / 3 * q * α) (h2 : γ = q ^ 3 / 36 * α)
    (h3 : β + γ = -(11 / 36) * q ^ 2 * α) :
    correctionMass τ x ≤ 7 * τ ^ 2 * (α * spread x + γ) := by
  have h4 : ∀ i, x i * (τ * (1 / x i - 1)) ^ 2
      ≤ τ ^ 2 * (α * (x i - 1) ^ 2 + β * (x i - 1) + γ) := fun i => by
    have hi := hx i
    have e : x i * (τ * (1 / x i - 1)) ^ 2 = τ ^ 2 * ((x i - 1) ^ 2 / x i) := by
      field_simp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg τ)
    rw [div_le_iff₀ hi]
    have h5 : 0 ≤ α * ((x i - 1 - q / 6) ^ 2 * (x i - 1 + q)) :=
      mul_nonneg hα (mul_nonneg (sq_nonneg _) (by linarith [hq i]))
    linear_combination h5 - (x i - 1) ^ 2 * h1 - h2 - (x i - 1) * h3
  have h6 : ∑ i, (x i - 1) = 0 := by
    simp only [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    norm_num
  rw [correctionMass]
  refine (Finset.sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h6, spread]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `T ≤ 7 τ² d / m` if every `x_i ≥ m > 0`. -/
theorem correctionMass_le_div {x : Fin 7 → ℝ} (τ : ℝ) {m : ℝ} (hm : 0 < m) (hx : ∀ i, m ≤ x i) :
    correctionMass τ x ≤ 7 * τ ^ 2 * spread x / m := by
  have h4 : ∀ i, x i * (τ * (1 / x i - 1)) ^ 2 ≤ τ ^ 2 / m * (x i - 1) ^ 2 := fun i => by
    have hi := hm.trans_le (hx i)
    have e : x i * (τ * (1 / x i - 1)) ^ 2 = τ ^ 2 * (x i - 1) ^ 2 / x i := by
      field_simp
      ring
    rw [e, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hm (hx i)
  rw [correctionMass]
  refine (Finset.sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, spread]
  ring

/-- `∑_{i < j} (x_i - x_j)² = 49 d` for seven numbers with sum seven. -/
theorem sum_pair_sq {x : Fin 7 → ℝ} (hsum : ∑ i, x i = 7) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 = 49 * spread x := by
  have h : ∀ i : Fin 7, Finset.Ioi i = Finset.univ.filter fun j => i < j := fun i => by
    ext j; simp
  have h7 : x 6 = 7 - x 0 - x 1 - x 2 - x 3 - x 4 - x 5 := by
    simp only [Fin.sum_univ_seven] at hsum
    linarith
  simp only [h, Finset.sum_filter, spread, Fin.sum_univ_seven, h7]
  norm_num [Fin.lt_def]
  ring

/-- `d R ≥ d (1 - 6 d)` (`main.tex` lines 2562–2566). -/
theorem spread_mul_pairRatio_ge {x : Fin 7 → ℝ} (hsum : ∑ i, x i = 7) (hx : ∀ i, 0 < x i)
    (hd : spread x < 0.1176) :
    spread x * (1 - 6 * spread x) ≤ spread x * pairRatio x := by
  classical
  rw [pairRatio]
  split_ifs with h0
  · rw [h0]; norm_num
  have hd0 : 0 ≤ spread x := by rw [spread]; positivity
  have hpos : 0 < spread x := lt_of_le_of_ne hd0 (Ne.symm h0)
  refine mul_le_mul_of_nonneg_left ?_ hd0
  have h1 : ∀ i, ∀ j ∈ Finset.Ioi i, (x i - x j) ^ 2 / (49 * spread x) * (1 - 6 * spread x)
      ≤ (x i - x j) ^ 2 / (49 * spread x) * (4 * x i * x j / (x i + x j) ^ 2) := fun i j hj => by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    have hs : 0 < x i + x j := add_pos (hx i) (hx j)
    rw [le_div_iff₀ (by positivity)]
    -- Cauchy for the other five numbers
    have h2 : ((x i - 1) + (x j - 1)) ^ 2
        ≤ 5 * (7 * spread x - (x i - 1) ^ 2 - (x j - 1) ^ 2) := by
      have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have e1 := Finset.add_sum_erase Finset.univ (fun l => x l - 1) (Finset.mem_univ i)
      have e2 := Finset.add_sum_erase (Finset.univ.erase i) (fun l => x l - 1) hj'
      have e3 := Finset.add_sum_erase Finset.univ (fun l => (x l - 1) ^ 2) (Finset.mem_univ i)
      have e4 := Finset.add_sum_erase (Finset.univ.erase i) (fun l => (x l - 1) ^ 2) hj'
      have e5 : ∑ l, (x l - 1) = 0 := by
        simp only [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        norm_num
      have e6 : ∑ l, (x l - 1) ^ 2 = 7 * spread x := by rw [spread]; ring
      have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ.erase i).erase j)
        (f := fun l => x l - 1)
      rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin] at h3
      rw [e5] at e1
      rw [e6] at e3
      have e7 : ∑ l ∈ (Finset.univ.erase i).erase j, (x l - 1) = -((x i - 1) + (x j - 1)) := by
        linarith
      have e8 : ∑ l ∈ (Finset.univ.erase i).erase j, (x l - 1) ^ 2
          = 7 * spread x - (x i - 1) ^ 2 - (x j - 1) ^ 2 := by linarith
      rw [e7, e8] at h3
      push_cast at h3
      linarith
    generalize spread x = d at *
    obtain ⟨a, ha⟩ : ∃ a, a = x i + x j - 2 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = x i - x j := ⟨_, rfl⟩
    have ei : x i = 1 + (a + b) / 2 := by rw [ha, hb]; ring
    have ej : x j = 1 + (a - b) / 2 := by rw [ha, hb]; ring
    rw [ei, ej] at h2 ⊢
    have h4 : 0 ≤ (5 * d * (1 + 6 / 5 * a) ^ 2) * 2 + a ^ 2 * (1.4 - 8.4 * d) := by
      have : 0 ≤ 1.4 - 8.4 * d := by linarith
      positivity
    nlinarith
  calc (1 : ℝ) - 6 * spread x
      = ∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 / (49 * spread x) * (1 - 6 * spread x) := by
        simp only [← Finset.sum_mul, ← Finset.sum_div]
        rw [sum_pair_sq hsum, div_self (by positivity), one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum (h1 i)

/-- The majorant with explicit constants: `T ≤ κ (d + q³ / 36)` if `6 d ≤ q²`. -/
theorem correctionMass_le_of_sq {x : Fin 7 → ℝ} (hsum : ∑ i, x i = 7) (hx : ∀ i, 0 < x i) (τ : ℝ)
    {q κ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hq : 6 * spread x ≤ q ^ 2)
    (hκ : 7 * τ ^ 2 ≤ κ * ((1 - q) * (1 + q / 6) ^ 2)) :
    correctionMass τ x ≤ κ * (spread x + q ^ 3 / 36) := by
  have h0 : 0 < (1 - q) * (1 + q / 6) ^ 2 := mul_pos (by linarith) (by positivity)
  have hd : 0 ≤ spread x := by rw [spread]; positivity
  obtain ⟨α, hα⟩ : ∃ α, α = 1 / ((1 - q) * (1 + q / 6) ^ 2) := ⟨_, rfl⟩
  have hα0 : 0 < α := hα ▸ one_div_pos.mpr h0
  have hα1 : α * ((1 - q) * (1 + q / 6) ^ 2) = 1 := by rw [hα]; exact one_div_mul_cancel h0.ne'
  have h1 := correctionMass_le hsum hx τ (q := q) (α := α) (β := 1 - α + 2 / 3 * q * α)
    (γ := q ^ 3 / 36 * α) (fun i => by
      have h2 := abs_le_of_sq_le_sq ((sq_sub_one_le_spread hsum i).trans hq) hq0.le
      linarith [neg_abs_le (x i - 1)]) hα0.le (by ring) rfl (by linear_combination -hα1)
  have h3 : 7 * τ ^ 2 * α ≤ κ := by
    have h4 := mul_le_mul_of_nonneg_right hκ hα0.le
    rw [mul_assoc κ, mul_comm ((1 - q) * _) α, hα1, mul_one] at h4
    exact h4
  have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ spread x + q ^ 3 / 36)
  linarith

/-- The case `.08 ≤ d` on a subinterval `[d₀, d₁]` (`main.tex` lines 2584–2611): with
`T ≤ κ (d + c)` the sum is positive if a convex quadratic in `d` is negative at both ends. -/
theorem lastSumI_pos {x : Fin 7 → ℝ} {z κ c d₀ d₁ : ℝ} (hsum : ∑ i, x i = 7)
    (hx : ∀ i, 0 < x i) (hd : spread x < 0.1176) (hz : 0 < z) (hz' : z < 0.16) (h0 : 0 ≤ d₀)
    (hd0 : d₀ ≤ spread x) (hd1 : spread x ≤ d₁)
    (hT : correctionMass 0.030 x ≤ κ * (spread x + c)) (hκ : 0 ≤ κ)
    (e0 : (0.111 + 0.0379 * d₀ + 1.803 * (κ * (d₀ + c))) ^ 2
      < 1.6 * ((0.2608 - 0.6 * d₀) * d₀ - 0.00456 - 1.842 * (κ * (d₀ + c))))
    (e1 : (0.111 + 0.0379 * d₁ + 1.803 * (κ * (d₁ + c))) ^ 2
      < 1.6 * ((0.2608 - 0.6 * d₁) * d₁ - 0.00456 - 1.842 * (κ * (d₁ + c)))) :
    0 < lastSumI x z := by
  have hR := spread_mul_pairRatio_ge hsum hx hd
  have hT0 : 0 ≤ correctionMass 0.030 x := by
    rw [correctionMass]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i).le (sq_nonneg _)
  rw [lastSumI]
  generalize correctionMass 0.030 x = T at *
  generalize pairRatio x = R at *
  have hA : 0.1028 * spread x - 0.00456 ≤ 0.308 * spreadGain x * spread x := by
    have h9 : 0 < 9 + 23 * spread x := by linarith
    rw [spreadGain, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ h9]
    nlinarith [sq_nonneg (spread x - 0.1)]
  generalize spreadGain x = A at *
  generalize spread x = d at *
  -- the first quotient
  have hw : 0 < 1 - 0.2407 * z := by linarith
  have h1 : 1.7 + 0.4091 * z ≤ 1.7 / (1 - 0.2407 * z) := by
    rw [le_div_iff₀ hw]
    nlinarith [mul_pos hz hz]
  -- the quadratic in `d` is negative on the interval
  have h2 : (0.111 + 0.0379 * d + 1.803 * (κ * (d + c))) ^ 2
      < 1.6 * ((0.2608 - 0.6 * d) * d - 0.00456 - 1.842 * (κ * (d + c))) := by
    rcases eq_or_lt_of_le (hd0.trans hd1) with h | h
    · obtain rfl : d = d₀ := le_antisymm (hd1.trans h.ge) hd0
      exact e0
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
          d = a * d₀ + b * d₁ := by
        have h3 : 0 < d₁ - d₀ := by linarith
        refine ⟨(d₁ - d) / (d₁ - d₀), (d - d₀) / (d₁ - d₀), div_nonneg (by linarith) h3.le,
          div_nonneg (by linarith) h3.le, ?_, ?_⟩
        · field_simp; ring
        · field_simp; ring
      obtain rfl : a = 1 - b := by linarith
      have h4 : 0 ≤ (1 - b) * b * (d₁ - d₀) ^ 2 := by positivity
      have h5 : 0 ≤ (1 - b) * b * (d₁ - d₀) ^ 2 * (0.0379 + 1.803 * κ) ^ 2 := by positivity
      rcases eq_or_lt_of_le hb with rfl | hb'
      · simpa using e0
      · have h6 := mul_lt_mul_of_pos_left e1 hb'
        have h7 := mul_le_mul_of_nonneg_left e0.le ha
        linear_combination h6 + h7 + 0.96 * h4 + h5
  -- the quadratic in `z`
  have h3 : 0.111 + 0.0379 * d + 1.803 * T ≤ 0.111 + 0.0379 * d + 1.803 * (κ * (d + c)) := by
    linarith
  have hd2 : 0 ≤ d := h0.trans hd0
  have h4 : (0.111 + 0.0379 * d + 1.803 * T) ^ 2
      ≤ (0.111 + 0.0379 * d + 1.803 * (κ * (d + c))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  have h5 : 0 < 0.4 * z ^ 2 - (0.111 + 0.0379 * d + 1.803 * T) * z
      + ((0.058 + 0.308 * A + 0.10 * R) * d - 1.842 * T) := by
    have h6 := sq_nonneg (z - 1.25 * (0.111 + 0.0379 * d + 1.803 * T))
    linarith
  have h7 := div_pos h5 hz
  have h8 : (0.4 * z ^ 2 - (0.111 + 0.0379 * d + 1.803 * T) * z
      + ((0.058 + 0.308 * A + 0.10 * R) * d - 1.842 * T)) / z
      = 0.4 * z - (0.111 + 0.0379 * d + 1.803 * T)
        + ((0.058 + 0.308 * A + 0.10 * R) * d - 1.842 * T) / z := by
    field_simp
  rw [h8] at h7
  linarith

/-- The case `d < .08` (`main.tex` lines 2571–2581). -/
theorem lastSumII_pos {x : Fin 7 → ℝ} {z : ℝ} (hsum : ∑ i, x i = 7) (hx : ∀ i, 0 < x i)
    (hd : spread x < 0.08) (hz : 0 < z) (hz' : z < 0.16) : 0 < lastSumII x z := by
  have hd0 : 0 ≤ spread x := by rw [spread]; positivity
  have hR := spread_mul_pairRatio_ge hsum hx (by linarith)
  have hT := correctionMass_le_div (x := x) 0.0475 (m := 0.307) (by norm_num) fun i => by
    have h2 := abs_le_of_sq_le_sq (b := 0.693) ((sq_sub_one_le_spread hsum i).trans
      (by linarith)) (by norm_num)
    linarith [neg_abs_le (x i - 1)]
  have hT' : correctionMass 0.0475 x ≤ 0.0515 * spread x :=
    hT.trans (by rw [div_le_iff₀ (by norm_num)]; linarith)
  rw [lastSumII]
  generalize correctionMass 0.0475 x = T at *
  generalize pairRatio x = R at *
  have hA : (0.6 * spread x - 0.04) * spread x ≤ 0.308 * spreadGain x * spread x := by
    refine mul_le_mul_of_nonneg_right ?_ hd0
    have h9 : 0 < 9 + 23 * spread x := by linarith
    rw [spreadGain, mul_div_assoc', le_div_iff₀ h9]
    nlinarith
  generalize spreadGain x = A at *
  generalize spread x = d at *
  have hw : 0 < 1 - 0.2407 * z := by linarith
  have h1 : 1.92 + 0.46 * z ≤ 1.92 / (1 - 0.2407 * z) := by
    rw [le_div_iff₀ hw]
    nlinarith [mul_pos hz hz]
  have h2 : 0 ≤ ((0.0536 + 0.308 * A + 0.10 * R) * d - 2.186 * T) / z :=
    div_nonneg (by nlinarith) hz.le
  linarith

set_option linter.unusedVariables false in
/-- **Chapter II.7.** The inequalities (E.25a) and (E.25b) are impossible for `∑ x_i = 7`,
`.16 < x_i < 1.84`, `d < .1176` and `0 < z < .16`. -/
theorem lastSums_exclusion {x : Fin 7 → ℝ} {z : ℝ} (hsum : ∑ i, x i = 7)
    (hx : ∀ i, 0.16 < x i) (hx' : ∀ i, x i < 1.84) (hd : spread x < 0.1176)
    (hz : 0 < z) (hz' : z < 0.16)
    (hI : 0.08 ≤ spread x → lastSumI x z ≤ 0) (hII : spread x < 0.08 → lastSumII x z ≤ 0) :
    False := by
  have hpos : ∀ i, 0 < x i := fun i => by linarith [hx i]
  rcases lt_or_ge (spread x) 0.08 with h | h
  · exact absurd (hII h) (not_le.mpr (lastSumII_pos hsum hpos h hz hz'))
  refine absurd (hI h) (not_le.mpr ?_)
  rcases le_total (spread x) 0.095 with h1 | h1
  · exact lastSumI_pos hsum hpos hd hz hz' (by norm_num) h h1
      (correctionMass_le_of_sq hsum hpos _ (q := 0.755) (κ := 0.02029) (by norm_num) (by norm_num)
        (by linarith) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (spread x) 0.108 with h2 | h2
  · exact lastSumI_pos hsum hpos hd hz hz' (by norm_num) h1 h2
      (correctionMass_le_of_sq hsum hpos _ (q := 0.805) (κ := 0.02512) (by norm_num) (by norm_num)
        (by linarith) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  · exact lastSumI_pos hsum hpos hd hz hz' (by norm_num) h2 hd.le
      (correctionMass_le_of_sq hsum hpos _ (q := 0.84) (κ := 0.0303) (by norm_num) (by norm_num)
        (by linarith) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)

end HarmonicMap
