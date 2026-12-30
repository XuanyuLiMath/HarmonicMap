module

public import HarmonicMap.SixSphere.SelfAKEigen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# Off-diagonal cost for radially even coefficients

III.5A.3 of `main.tex`. Estimate the unmodified pair by the larger
eigenvalue. The two corrections use the individual half-sum bounds.
-/

public section

namespace HarmonicMap

private theorem ak_even_eigen_bounds {K a b p : ℝ}
    (hp : 0 ≤ p) (hK : 0 ≤ K) (hk : K ≤ 7.114 * p)
    (hb : b ^ 2 ≤ 0.75 * K ^ 2 - 1.5 * a ^ 2) :
    |a| + |b| ≤ 7.96 * p ∧ |a| ≤ 5.04 * p ∧ |b| ≤ 6.17 * p := by
  have hh := pow_le_pow_left₀ hK hk 2
  refine ⟨le_of_sq_le_sq ?_ (by positivity), le_of_sq_le_sq ?_ (by positivity),
    le_of_sq_le_sq ?_ (by positivity)⟩
  · have hd := sq_nonneg (1.5 * |a| - |b|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at hd
    rw [add_sq, sq_abs, sq_abs]
    linarith only [hd, hb, hh, sq_nonneg p]
  · rw [sq_abs]
    linarith only [sq_nonneg b, hb, hh, sq_nonneg p]
  · rw [sq_abs]
    linarith only [sq_nonneg a, hb, hh, sq_nonneg p]

private theorem ak_even_entries (A B p t S N : ℝ)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 26.775)
    (h : |A| + |B| ≤ 7.96 * p) (ha : |A| ≤ 5.04 * p) (hb : |B| ≤ 6.17 * p) :
    -(8.582 * p * S ^ 2 + 8.24 * p * N ^ 2) ≤
      (1 + 0.002 * t) * A * S ^ 2 + 2 * (1 - t / 600) * B * S * N + A * N ^ 2 := by
  have ha' : 0.002 * t * |A| ≤ 0.342 * p := by
    linarith only [mul_le_mul_of_nonneg_right ht' (abs_nonneg A), ha, hp]
  have hb' : t / 600 * |B| ≤ 0.28 * p := by
    linarith only [mul_le_mul_of_nonneg_right ht' (abs_nonneg B), hb, hp]
  have h₁ : -(|B| * (S ^ 2 + N ^ 2)) ≤ 2 * B * S * N ∧
      2 * B * S * N ≤ |B| * (S ^ 2 + N ^ 2) := by
    apply abs_le.mp
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have he := mul_nonneg (abs_nonneg B) (sq_nonneg (|S| - |N|))
    rw [sub_sq, sq_abs, sq_abs] at he
    linarith only [he]
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs A) (by positivity : 0 ≤ 1 + 0.002 * t)
  have h₃ : 0 ≤ S ^ 2 + N ^ 2 := by positivity
  linarith only [h₁.1, mul_le_mul_of_nonneg_left h₁.2 ht,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg S), mul_le_mul_of_nonneg_right h h₃,
    mul_le_mul_of_nonneg_right (neg_le_abs A) (sq_nonneg N),
    mul_le_mul_of_nonneg_right ha' (sq_nonneg S), mul_le_mul_of_nonneg_right hb' h₃]

/-- Both slopes in the off-diagonal part of (AK2). -/
theorem self_ak_eigen_even {m : Fin 6 → ℝ} {K p t : ℝ}
    (ht : ∑ i, m i = 0) (hn : ∑ i, m i ^ 2 = 1.5 * K ^ 2)
    (hp : 0 ≤ p) (hk : 0 ≤ K) (hk' : K ≤ 7.114 * p)
    (ht₀ : 0 ≤ t) (ht' : t ≤ 26.775) {i j : Fin 6} (hij : i ≠ j) (S N : ℝ) :
    let A := (m i + m j) / 2
    let B := (m j - m i) / 2
    (-(8.582 * p * S ^ 2 + 8.24 * p * N ^ 2) ≤
      (1 + 0.002 * t) * A * S ^ 2 + 2 * (1 - t / 600) * B * S * N + A * N ^ 2) := by
  obtain ⟨h, ha, hb⟩ := ak_even_eigen_bounds hp hk hk' (self_ak_eigen_pair ht hn hij)
  exact ak_even_entries _ _ p t S N hp ht₀ ht' h ha hb

end HarmonicMap
