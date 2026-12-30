module

public import HarmonicMap.Defs.SixSphereComparison
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.SelfG13Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The correction mass at the improved least axis

III.1.21, `main.tex` lines 9269–9280. Expand the reciprocal at the
mean of the first six axes. The linear term sums to zero, and each
quadratic remainder is controlled using the lower bound on that axis.
-/

open Finset

public section

namespace HarmonicMap

private theorem g_thirteen_entry {a y : ℝ} (ha : 0.553 ≤ a) (hy : 1.14 ≤ y) :
    a * (0.030 * (1 / a - 1)) ^ 2 ≤
      y * (0.030 * (1 / y - 1)) ^ 2 + 0.0009 * (1 - 1 / y ^ 2) * (a - y) +
        (0.0088 / 7) * (a - y) ^ 2 := by
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hy' : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have hr : 0.0009 / (a * y ^ 2) ≤ 0.0088 / 7 := by
    rw [div_le_iff₀ (mul_pos ha' (pow_pos hy' 2))]
    linarith only [mul_le_mul ha (pow_le_pow_left₀ (by norm_num) hy 2)
      (sq_nonneg _) ha'.le]
  have he : a * (0.030 * (1 / a - 1)) ^ 2 =
      y * (0.030 * (1 / y - 1)) ^ 2 + 0.0009 * (1 - 1 / y ^ 2) * (a - y) +
        (0.0009 / (a * y ^ 2)) * (a - y) ^ 2 := by
    field_simp
    ring
  rw [he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr (sq_nonneg _))

private theorem g_thirteen_base {ℓ : ℝ} (hl : 0.10 ≤ ℓ) (hl' : ℓ < 0.16) :
    let y := (7 - ℓ) / 6
    let B := 0.0063 * ((1 - ℓ) ^ 2 / 6) / (ℓ * y)
    6 * (y * (0.030 * (1 / y - 1)) ^ 2) + ℓ * (0.030 * (1 / ℓ - 1)) ^ 2 = B ∧
      B ≤ 0.00747 := by
  intro y B
  have hy : 1.14 ≤ y := by unfold y; linarith only [hl']
  have hl₀ : 0 < ℓ := lt_of_lt_of_le (by norm_num) hl
  have hy₀ : 0 < y := lt_of_lt_of_le (by norm_num) hy
  unfold B
  constructor
  · field_simp
    unfold y
    ring
  · rw [div_le_iff₀ (mul_pos hl₀ hy₀)]
    have hb := pow_le_pow_left₀ (by linarith only [hl'] : 0 ≤ 1 - ℓ)
      (by linarith only [hl] : 1 - ℓ ≤ 0.90) 2
    linarith only [hb, mul_le_mul hl hy (by norm_num) hl₀.le]

/-- In the least-axis interval of (G13) the correction is at most the
cost at equal first-six axes plus `.0088` times their centered variance. -/
theorem self_g_thirteen_mass {x : Fin 7 → ℝ} (ha : Antitone x) (hs : ∑ i, x i = 7)
    (hl : 0.10 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) < 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let y := (7 - ℓ) / 6
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let T := correctionMass 0.030 x
    T ≤ 0.0063 * ((1 - ℓ) ^ 2 / 6) / (ℓ * y) + 0.0088 * v ∧ T < 0.008 := by
  intro ℓ y v T
  have h₆ : 0.553 < x 5 := (self_g_thirteen_frame ha hs hl hl' hv).2.1
  have hi (i : Fin 6) : 0.553 ≤ x i.castSucc :=
    h₆.le.trans (ha (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt))
  have hy : 1.14 ≤ y := by unfold y ℓ; linarith only [hl']
  have hr : ∑ i : Fin 6, (x i.castSucc - y) = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    simp only [y, ℓ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hs]
  have hr' : ∑ i : Fin 6, (x i.castSucc - y) ^ 2 = 7 * v :=
    (self_ea_split hs (hl'.le.trans (by norm_num))).1
  have hsum := sum_le_sum (s := univ) fun i _ => g_thirteen_entry (hi i) hy
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum, ← mul_sum, hr, hr'] at hsum
  obtain ⟨hbase, hmax⟩ := g_thirteen_base hl hl'
  have hT : T ≤ 0.0063 * ((1 - ℓ) ^ 2 / 6) / (ℓ * y) + 0.0088 * v := by
    unfold T correctionMass
    rw [Fin.sum_univ_castSucc]
    unfold y ℓ at hsum ⊢
    linarith only [hsum, hbase]
  refine ⟨hT, hT.trans_lt ?_⟩
  unfold v y ℓ
  linarith only [hmax, hv]

end HarmonicMap
