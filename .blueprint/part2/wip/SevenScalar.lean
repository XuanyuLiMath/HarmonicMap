module

public import HarmonicMap.Defs.SixSphere

/-!
# Scalar inequalities for the test with one omitted column

`main.tex` lines 2290–2551 (the seven-column test).  These are the real-number facts behind the
test `sevenTest` of chapter II.6: the lower bound `1 + 0.23 Z ≤ χ₀` on the shift (`seven_chi_ge`,
line 2312), the bound `∑ 1/x_i ≤ 11.52` on the inverse moments (`sum_inv_le`), the elementary
bounds on the column coefficients `c_i = (0.6 + τ(1/x_i - 1))² x_i` (`seven_coeff_bounds`), and
the final quadratic form in `(|β|, G, H)` that closes the test (`seven_column_scalar`, the
sum-of-squares certificate of lines 2520–2551).
-/

open scoped BigOperators

@[expose] public section

namespace HarmonicMap

/-- The shift lower bound (`main.tex` line 2312): with `s > 0.976`, `0 ≤ B`, `t > 0`, the gap
`8(1 - B - s) ≤ t + 6B`, `Z = (t + 6B)/s < 0.16` and `ρ = √s`, one has
`1 + 0.23 Z ≤ (13.5 s + 58.125 B) / ((13.5 - 4 t) ρ)`. -/
theorem seven_chi_ge {s B t ρ Z : ℝ} (hs : 0.976 < s) (hs1 : s + B ≤ 1) (hB : 0 ≤ B)
    (ht : 0 < t) (hgap : 8 * (1 - B - s) ≤ t + 6 * B) (hZ : Z = (t + 6 * B) / s)
    (hZ1 : Z < 0.16) (hρ : 0 < ρ) (hρs : ρ ^ 2 = s) :
    1 + 0.23 * Z ≤ (13.5 * s + 58.125 * B) / ((13.5 - 4 * t) * ρ) := by
  have hs0 : (0:ℝ) < s := by linarith
  have hPs : t + 6 * B < 0.16 * s := by
    have h := hZ1; rw [hZ, div_lt_iff₀ hs0] at h; linarith
  have hsle1 : s ≤ 1 := by linarith
  have hP16 : t + 6 * B < 0.16 := by nlinarith
  have hden1 : 0 < 13.5 - 4 * t := by nlinarith
  have hden : 0 < (13.5 - 4 * t) * ρ := mul_pos hden1 hρ
  have hrho : ρ ≤ (1 + s) / 2 := by nlinarith [sq_nonneg (ρ - 1)]
  have hς : 0 ≤ (t + 6 * B) / 8 + B - (1 - s) := by linarith
  have hcoef : 0 ≤ (s + 0.23 * (t + 6 * B)) * (13.5 - 4 * t) :=
    mul_nonneg (by linarith) hden1.le
  have step1 : (s + 0.23 * (t + 6 * B)) * ((13.5 - 4 * t) * ρ)
      ≤ (s + 0.23 * (t + 6 * B)) * (13.5 - 4 * t) * ((1 + s) / 2) := by
    calc (s + 0.23 * (t + 6 * B)) * ((13.5 - 4 * t) * ρ)
        = (s + 0.23 * (t + 6 * B)) * (13.5 - 4 * t) * ρ := by ring
      _ ≤ (s + 0.23 * (t + 6 * B)) * (13.5 - 4 * t) * ((1 + s) / 2) :=
          mul_le_mul_of_nonneg_left hrho hcoef
  have step2 : (s + 0.23 * (t + 6 * B)) * (13.5 - 4 * t) * ((1 + s) / 2)
      ≤ (13.5 * s + 58.125 * B) * s := by
    nlinarith [hς, hB, ht.le, mul_nonneg ht.le (sq_nonneg (1 - s)),
      mul_nonneg hς (by linarith : (0:ℝ) ≤ t + 6 * B),
      mul_nonneg hB (by linarith : (0:ℝ) ≤ s - 0.976),
      mul_nonneg hB (by linarith : (0:ℝ) ≤ 0.16 - (t + 6 * B)),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - s)
        (by linarith : (0:ℝ) ≤ t + 6 * B)) (by linarith : (0:ℝ) ≤ 6 * B),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ t + 6 * B)
        (by linarith : (0:ℝ) ≤ t + 6 * B)) (by linarith : (0:ℝ) ≤ s - 0.976)]
  have key : (s + 0.23 * (t + 6 * B)) * ((13.5 - 4 * t) * ρ) ≤ (13.5 * s + 58.125 * B) * s :=
    le_trans step1 step2
  have hlhs : 1 + 0.23 * Z = (s + 0.23 * (t + 6 * B)) / s := by
    rw [hZ]; field_simp
  rw [hlhs]
  exact (div_le_div_iff₀ hs0 hden).mpr key

/-- The bound on the inverse moments (`main.tex` lines 2290–2300): for `x_i > 0.16`, `∑ x_i = 7`
and spread `< 0.1176`, one has `∑ 1/x_i ≤ 11.52`. -/
theorem sum_inv_le {x : Fin 7 → ℝ} (hx : ∀ i, 0.16 < x i) (hsum : ∑ i, x i = 7)
    (hd : spread x < 0.1176) : ∑ i, 1 / x i ≤ 11.52 := by
  have hpt : ∀ i, 1 / x i ≤ 4.81 * ((x i) ^ 2 - 2.44 * x i + 1.6644) := by
    intro i
    have hx0 : (0:ℝ) < x i := by linarith [hx i]
    rw [div_le_iff₀ hx0]
    nlinarith [hx i, sq_nonneg (x i - 1.14),
      mul_nonneg (by linarith [hx i] : (0:ℝ) ≤ x i - 0.16) (sq_nonneg (x i - 1.14))]
  have hsumsq : ∑ i, (x i - 1) ^ 2 = 7 * spread x := by unfold spread; ring
  have hexp : ∑ i, (x i - 1) ^ 2
      = (∑ i, (x i) ^ 2) - 2 * (∑ i, x i) + 7 := by
    rw [Finset.sum_congr rfl (fun i _ => (by ring : (x i - 1) ^ 2 = (x i) ^ 2 - 2 * x i + 1))]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsq : ∑ i, (x i) ^ 2 = 7 + 7 * spread x := by linarith [hsumsq, hexp, hsum]
  have hrw : ∑ i, 4.81 * ((x i) ^ 2 - 2.44 * x i + 1.6644)
      = 4.81 * ((∑ i, (x i) ^ 2) - 2.44 * (∑ i, x i) + 1.6644 * 7) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  calc ∑ i, 1 / x i ≤ ∑ i, 4.81 * ((x i) ^ 2 - 2.44 * x i + 1.6644) :=
        Finset.sum_le_sum (fun i _ => hpt i)
    _ = 4.81 * ((∑ i, (x i) ^ 2) - 2.44 * (∑ i, x i) + 1.6644 * 7) := hrw
    _ ≤ 11.52 := by rw [hsq, hsum]; nlinarith [hd]

/-- The elementary per-axis bounds behind `seven_coeff_bounds`, for one eigenvalue `x` and one of
the two admissible values of `τ`. -/
private theorem seven_coeff_point {x τ : ℝ} (hx : 0.16 < x) (hx1 : x < 1.84)
    (hτ : τ = 0.030 ∨ τ = 0.0475) :
    0.086 ≤ (0.6 + τ * (1 / x - 1)) ^ 2 * x ∧
    (0.6 + τ * (1 / x - 1)) ^ 2 * x ≤ 0.6326 ∧
    ((0.6 + τ * (1 / x - 1)) ^ 2 * x - 0.36) ^ 2 ≤ 0.1296 * (x - 1) ^ 2 ∧
    0.36 * x + 1.2 * τ * (1 - x) ≤ (0.6 + τ * (1 / x - 1)) ^ 2 * x ∧
    (0.6 + τ * (1 / x - 1)) ^ 2 * x ≤ 0.36 * x + 1.2 * τ * (1 - x) + τ ^ 2 * 6.25 * (1 - x) ^ 2 ∧
    (0.6 + τ * (1 / x - 1)) * x = 0.6 * x + τ * (1 - x) := by
  have hx0 : (0:ℝ) < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hivpos : (0:ℝ) < 1 / x := by positivity
  have hivle : 1 / x ≤ 6.25 := by rw [div_le_iff₀ hx0]; linarith
  have hw : (0.6 + τ * (1 / x - 1)) * x = 0.6 * x + τ * (1 - x) := by field_simp
  have hceq : (0.6 + τ * (1 / x - 1)) ^ 2 * x = (0.6 * x + τ * (1 - x)) ^ 2 / x := by
    rw [← hw]; field_simp
  have hc3 : (0.6 + τ * (1 / x - 1)) ^ 2 * x
      = 0.36 * x + 1.2 * τ * (1 - x) + τ ^ 2 * (1 - x) ^ 2 * (1 / x) := by
    field_simp; ring
  have hd1 : 0.36 * x + 1.2 * τ * (1 - x) ≤ (0.6 + τ * (1 / x - 1)) ^ 2 * x := by
    rw [hc3]; nlinarith [mul_nonneg (mul_nonneg (sq_nonneg τ) (sq_nonneg (1 - x))) hivpos.le]
  have hd2 : (0.6 + τ * (1 / x - 1)) ^ 2 * x
      ≤ 0.36 * x + 1.2 * τ * (1 - x) + τ ^ 2 * 6.25 * (1 - x) ^ 2 := by
    rw [hc3]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg τ) (sq_nonneg (1 - x)))
      (by linarith : (0:ℝ) ≤ 6.25 - 1 / x)]
  refine ⟨?_, ?_, ?_, hd1, hd2, hw⟩
  · rw [hceq, le_div_iff₀ hx0]
    rcases hτ with rfl | rfl <;>
      nlinarith [hx, hx1, sq_nonneg (x - 0.16),
        mul_nonneg (by linarith : (0:ℝ) ≤ x - 0.16) (by linarith : (0:ℝ) ≤ 1.84 - x)]
  · rw [hceq, div_le_iff₀ hx0]
    rcases hτ with rfl | rfl <;>
      nlinarith [hx, hx1, sq_nonneg (x - 0.16),
        mul_nonneg (by linarith : (0:ℝ) ≤ x - 0.16) (by linarith : (0:ℝ) ≤ 1.84 - x)]
  · have hc2 : (0.6 + τ * (1 / x - 1)) ^ 2 * x - 0.36
        = (x - 1) * ((0.6 - τ) ^ 2 - τ ^ 2 * (1 / x)) := by field_simp; ring
    have hmul : τ ^ 2 * (1 / x) ≤ τ ^ 2 * 6.25 := mul_le_mul_of_nonneg_left hivle (sq_nonneg τ)
    have hmul2 : 0 ≤ τ ^ 2 * (1 / x) := mul_nonneg (sq_nonneg τ) hivpos.le
    have hD0 : 0 ≤ (0.6 - τ) ^ 2 - τ ^ 2 * (1 / x) := by
      rcases hτ with rfl | rfl <;> nlinarith [hmul]
    have hD1 : (0.6 - τ) ^ 2 - τ ^ 2 * (1 / x) ≤ 0.36 := by
      rcases hτ with rfl | rfl <;> nlinarith [hmul2]
    have hDsq : ((0.6 - τ) ^ 2 - τ ^ 2 * (1 / x)) ^ 2 ≤ 0.1296 :=
      le_trans (pow_le_pow_left₀ hD0 hD1 2) (by norm_num)
    calc ((0.6 + τ * (1 / x - 1)) ^ 2 * x - 0.36) ^ 2
        = (x - 1) ^ 2 * ((0.6 - τ) ^ 2 - τ ^ 2 * (1 / x)) ^ 2 := by rw [hc2]; ring
      _ ≤ (x - 1) ^ 2 * 0.1296 := mul_le_mul_of_nonneg_left hDsq (sq_nonneg (x - 1))
      _ = 0.1296 * (x - 1) ^ 2 := by ring

/-- The bounds on the column coefficients `c_i = (0.6 + τ(1/x_i - 1))² x_i` (`main.tex` lines
2305–2320): each lies in `[0.086, 0.6326]`, `∑ (c_i - 0.36)² ≤ 0.10669`, `2.52 ≤ ∑ c_i ≤ 2.5279`
and `∑ (0.6 + τ(1/x_i - 1)) x_i = 4.2`. -/
theorem seven_coeff_bounds {x : Fin 7 → ℝ} {τ : ℝ} (hx : ∀ i, 0.16 < x i)
    (hx1 : ∀ i, x i < 1.84) (hsum : ∑ i, x i = 7) (hd : spread x < 0.1176)
    (hτ : τ = 0.030 ∨ τ = 0.0475 ∧ spread x < 0.08) :
    (∀ i, 0.086 ≤ (0.6 + τ * (1 / x i - 1)) ^ 2 * x i
        ∧ (0.6 + τ * (1 / x i - 1)) ^ 2 * x i ≤ 0.6326) ∧
      ∑ i, ((0.6 + τ * (1 / x i - 1)) ^ 2 * x i - 0.36) ^ 2 ≤ 0.10669 ∧
      2.52 ≤ ∑ i, (0.6 + τ * (1 / x i - 1)) ^ 2 * x i ∧
      ∑ i, (0.6 + τ * (1 / x i - 1)) ^ 2 * x i ≤ 2.5279 ∧
      ∑ i, (0.6 + τ * (1 / x i - 1)) * x i = 4.2 := by
  have hτ' : τ = 0.030 ∨ τ = 0.0475 := hτ.imp id (·.1)
  have hpt := fun i => seven_coeff_point (hx i) (hx1 i) hτ'
  have hsum1 : ∑ i, (1 - x i) = (0:ℝ) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hsumsq : ∑ i, (1 - x i) ^ 2 = 7 * spread x := by
    rw [Finset.sum_congr rfl (fun i _ => (by ring : (1 - x i) ^ 2 = (x i - 1) ^ 2))]
    unfold spread; ring
  refine ⟨fun i => ⟨(hpt i).1, (hpt i).2.1⟩, ?_, ?_, ?_, ?_⟩
  · calc ∑ i, ((0.6 + τ * (1 / x i - 1)) ^ 2 * x i - 0.36) ^ 2
        ≤ ∑ i, 0.1296 * (x i - 1) ^ 2 := Finset.sum_le_sum (fun i _ => (hpt i).2.2.1)
      _ = 0.1296 * ∑ i, (x i - 1) ^ 2 := by rw [Finset.mul_sum]
      _ = 0.1296 * (7 * spread x) := by
          rw [Finset.sum_congr rfl (fun i _ => (by ring : (x i - 1) ^ 2 = (1 - x i) ^ 2)),
            hsumsq]
      _ ≤ 0.10669 := by nlinarith [hd]
  · calc (2.52 : ℝ) = ∑ i, (0.36 * x i + 1.2 * τ * (1 - x i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum1]; ring
      _ ≤ ∑ i, (0.6 + τ * (1 / x i - 1)) ^ 2 * x i :=
          Finset.sum_le_sum (fun i _ => (hpt i).2.2.2.1)
  · calc ∑ i, (0.6 + τ * (1 / x i - 1)) ^ 2 * x i
        ≤ ∑ i, (0.36 * x i + 1.2 * τ * (1 - x i) + τ ^ 2 * 6.25 * (1 - x i) ^ 2) :=
          Finset.sum_le_sum (fun i _ => (hpt i).2.2.2.2.1)
      _ = 2.52 + τ ^ 2 * 6.25 * (7 * spread x) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum1, hsumsq]; ring
      _ ≤ 2.5279 := by
          rcases hτ with rfl | ⟨rfl, hd8⟩
          · nlinarith [hd]
          · nlinarith [hd8]
  · calc ∑ i, (0.6 + τ * (1 / x i - 1)) * x i
        = ∑ i, (0.6 * x i + τ * (1 - x i)) := Finset.sum_congr rfl (fun i _ => (hpt i).2.2.2.2.2)
      _ = 4.2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum1]; ring

/-- Sum-of-squares bound at `Z = 0`: the collected form plus `10 β²` is a nonnegative combination
of squares in `(|β|, G, H)`. -/
private lemma col_P0 {β G H : ℝ} (_hG : 0 ≤ G) (hH : 0 ≤ H) :
    0 ≤ ((-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
          + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
          + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
            - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H)))
        + 10 * β ^ 2 := by
  have hb0 : 0 ≤ |β| := abs_nonneg β
  have hbsq : |β| ^ 2 = β ^ 2 := sq_abs β
  nlinarith [sq_nonneg (|β| - 0.6 * G - 0.33 * H), sq_nonneg (G - 1.08 * H), hbsq,
    mul_nonneg hb0 _hG, mul_nonneg hb0 hH, mul_nonneg _hG hH, sq_nonneg G, sq_nonneg H, sq_nonneg β]

/-- Sum-of-squares bound at `Z = 0.16`: the collected form, with the slack `0.0368 N₁` and the
`(3.276 G + 9.896 H)²` subtraction, is a nonnegative combination of squares. -/
private lemma col_P1 {β G H : ℝ} (_hG : 0 ≤ G) (hH : 0 ≤ H) :
    0 ≤ ((-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
          + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
          + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
            - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H)))
        + 0.0368 * (2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
          + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2))
        + 10 * β ^ 2 - 16 / 360 * (3.276 * G + 9.896 * H) ^ 2 := by
  have hb0 : 0 ≤ |β| := abs_nonneg β
  have hbsq : |β| ^ 2 = β ^ 2 := sq_abs β
  nlinarith [sq_nonneg (|β| - 0.53 * G - 0.29 * H), sq_nonneg (G - 1.18 * H), hbsq,
    mul_nonneg hb0 _hG, mul_nonneg hb0 hH, mul_nonneg _hG hH, sq_nonneg G, sq_nonneg H, sq_nonneg β]

/-- The reduction of the seven-column form to the collected quadratic `χ₀² B₂ + χ₀ B₁ + B₀`, using
the pairing bounds, the mean term `M`, the cross term `β E` and `S ≤ 2.5279`. -/
private lemma col_red {β G H χ₀ S J J5 J' J5' I1 I2 E M : ℝ} (hχ0 : 0 ≤ χ₀) (hS : S ≤ 2.5279)
    (hJ : |J| ≤ 0.0375 * (G * H)) (hJ5 : |J5| ≤ 0.0815 * H ^ 2) (hJ' : |J'| ≤ 0.0341 * (G * H))
    (hJ5' : |J5'| ≤ 0.074 * H ^ 2)
    (hI1 : 0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G)
        - 0.00792 * (|β| + 5.197 * G) ^ 2 ≤ I1)
    (hI2 : |I2| ≤ 0.0973 * ((|β| + 5.197 * G) * H)) (hE : E ^ 2 ≤ 4.8 * (G ^ 2 + H ^ 2))
    (hM : 19.375 * (χ₀ - 0.6056) * β ^ 2 ≤ M) :
    χ₀ ^ 2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
      + χ₀ * (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
      + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
        - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H))
      ≤ 169 / 12 * χ₀ ^ 2 * (β ^ 2 + G ^ 2 + H ^ 2) - 70 / 3 * χ₀ ^ 2 * β ^ 2
        + 50 / 3 * χ₀ ^ 2 * H ^ 2 + χ₀ * (197 / 3 * J + 99 / 2 * J5) + 25 * J' + 25 / 2 * J5'
        + 6 * J + 12 * I1 + 12 * I2 + 6 * χ₀ * (β ^ 2 + G ^ 2) - 3 * (β ^ 2 + G ^ 2)
        - (0.13 + 23 / 4 * S) * (β ^ 2 + G ^ 2 + H ^ 2) + M - β * E := by
  have hbsq : |β| ^ 2 = β ^ 2 := sq_abs β
  have hβE : β * E ≤ 2 * β ^ 2 + 0.6 * (G ^ 2 + H ^ 2) := by nlinarith [sq_nonneg (β - E / 4), hE]
  have hSm : (0.13 + 23 / 4 * S) * (β ^ 2 + G ^ 2 + H ^ 2)
      ≤ 14.665425 * (β ^ 2 + G ^ 2 + H ^ 2) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 2.5279 - S by linarith)
      (show (0:ℝ) ≤ β ^ 2 + G ^ 2 + H ^ 2 by positivity)]
  have hJc : 0 ≤ χ₀ * (J + 0.0375 * (G * H)) :=
    mul_nonneg hχ0 (by linarith [(abs_le.1 hJ).1])
  have hJ5c : 0 ≤ χ₀ * (J5 + 0.0815 * H ^ 2) :=
    mul_nonneg hχ0 (by linarith [(abs_le.1 hJ5).1])
  nlinarith [hM, hβE, hSm, hI1, hJc, hJ5c, (abs_le.1 hJ').1, (abs_le.1 hJ5').1,
    (abs_le.1 hI2).1, (abs_le.1 hJ).1, hbsq]

/-- The sum-of-squares certificate that closes the seven-column test (`main.tex` lines 2520–2551).
The quadratic form in `(|β|, G, H)`, with the shift `χ₀ ≥ 1 + 0.23 Z`, `Z ∈ [0, 0.16]`, the mean
bound `36 β² ≤ Z (3.276 G + 9.896 H)²` and the pairing bounds, is nonnegative. -/
theorem seven_column_scalar {β G H χ₀ Z S J J5 J' J5' I1 I2 E M : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 0.16) (hχ : 1 + 0.23 * Z ≤ χ₀) (hS : S ≤ 2.5279)
    (hβ : 36 * β ^ 2 ≤ Z * (3.276 * G + 9.896 * H) ^ 2) (hJ : |J| ≤ 0.0375 * (G * H))
    (hJ5 : |J5| ≤ 0.0815 * H ^ 2) (hJ' : |J'| ≤ 0.0341 * (G * H)) (hJ5' : |J5'| ≤ 0.074 * H ^ 2)
    (hI1 : 0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G)
        - 0.00792 * (|β| + 5.197 * G) ^ 2 ≤ I1)
    (hI2 : |I2| ≤ 0.0973 * ((|β| + 5.197 * G) * H)) (hE : E ^ 2 ≤ 4.8 * (G ^ 2 + H ^ 2))
    (hM : 19.375 * (χ₀ - 0.6056) * β ^ 2 ≤ M) :
    0 ≤ 169 / 12 * χ₀ ^ 2 * (β ^ 2 + G ^ 2 + H ^ 2) - 70 / 3 * χ₀ ^ 2 * β ^ 2
        + 50 / 3 * χ₀ ^ 2 * H ^ 2 + χ₀ * (197 / 3 * J + 99 / 2 * J5) + 25 * J' + 25 / 2 * J5'
        + 6 * J + 12 * I1 + 12 * I2 + 6 * χ₀ * (β ^ 2 + G ^ 2) - 3 * (β ^ 2 + G ^ 2)
        - (0.13 + 23 / 4 * S) * (β ^ 2 + G ^ 2 + H ^ 2) + M - β * E := by
  have hχ0 : (0:ℝ) ≤ χ₀ := by linarith
  -- the three collected quadratic forms (B2, B1 and B0 of the plan)
  -- positivity `0 ≤ χ₀² B2 + χ₀ B1 + B0`
  have hB2 : 0 ≤ -37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2 := by
    nlinarith [hβ, mul_nonneg (show (0:ℝ) ≤ 0.16 - Z by linarith)
        (sq_nonneg (3.276 * G + 9.896 * H)), sq_nonneg (3.276 * G - 9.896 * H)]
  have hN1 : 0 ≤ 2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
      + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2) := by
    nlinarith [sq_nonneg (G - H), sq_nonneg β, sq_nonneg G, sq_nonneg H]
  have hiii : 0 ≤ ((-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
        + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
        + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
          - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H)))
      + 0.23 * Z * (2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
        + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)) := by
    have hP0 := col_P0 (β := β) hG hH
    have hP1 := col_P1 (β := β) hG hH
    have hp0 := mul_nonneg (show (0:ℝ) ≤ 0.16 - Z by linarith) hP0
    have hp1 := mul_nonneg hZ0 hP1
    have hb := mul_nonneg (show (0:ℝ) ≤ 16 / 360 by norm_num)
      (show (0:ℝ) ≤ Z * (3.276 * G + 9.896 * H) ^ 2 - 36 * β ^ 2 by linarith)
    have hident : 0.16 * (((-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
          + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
          + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
            - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H)))
        + 0.23 * Z * (2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
          + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)))
        = (0.16 - Z) * (((-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
            + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
            + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
              - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H)))
          + 10 * β ^ 2)
        + (Z * (((-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
            + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
            + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
              - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H)))
            + 0.0368 * (2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
              + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2))
            + 10 * β ^ 2 - 16 / 360 * (3.276 * G + 9.896 * H) ^ 2)
          + 16 / 360 * (Z * (3.276 * G + 9.896 * H) ^ 2 - 36 * β ^ 2)) := by ring
    have h16 : 0 ≤ 0.16 * (((-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
          + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
          + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
            - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H)))
        + 0.23 * Z * (2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
          + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2))) := by
      rw [hident]; exact add_nonneg hp0 (add_nonneg hp1 hb)
    linarith [h16]
  have t1 : 0 ≤ (χ₀ - 1) ^ 2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2) :=
    mul_nonneg (sq_nonneg _) hB2
  have t2 : 0.23 * Z * (2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
        + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2))
      ≤ (χ₀ - 1) * (2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
        + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith) hN1
  have key_pos : 0 ≤ χ₀ ^ 2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
      + χ₀ * (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
      + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
        - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H)) := by
    have hid2 : χ₀ ^ 2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
          + χ₀ * (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
          + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
            - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H))
        = (((-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
              + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)
              + (-24.293965 * β ^ 2 - 14.62954220736 * G ^ 2 - 16.190425 * H ^ 2
                - 2.16384576 * (|β| * G) - 1.1676 * (|β| * H) - 7.1455172 * (G * H)))
            + 0.23 * Z * (2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
              + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)))
          + ((χ₀ - 1) * (2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
              + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2))
            - 0.23 * Z * (2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2)
              + (203 / 8 * β ^ 2 + 6 * G ^ 2 - 2.4625 * (G * H) - 4.03425 * H ^ 2)))
          + (χ₀ - 1) ^ 2 * (-37 / 4 * β ^ 2 + 169 / 12 * G ^ 2 + 123 / 4 * H ^ 2) := by ring
    rw [hid2]
    exact add_nonneg (add_nonneg hiii (sub_nonneg.mpr t2)) t1
  exact le_trans key_pos
    (col_red hχ0 hS hJ hJ5 hJ' hJ5' hI1 hI2 hE hM)

end HarmonicMap
