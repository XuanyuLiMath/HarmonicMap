module

public import HarmonicMap.Defs.SelfMomentTwo
public import HarmonicMap.SixSphere.SelfMomentTwoRates
public import HarmonicMap.SixSphere.SelfEvenCollect
public import HarmonicMap.SixSphere.SelfEvenMonotone
import HarmonicMap.SixSphere.SelfG12Parity
import Mathlib.Tactic.Linarith

/-!
# Retaining degree four in the moment comparison

III.3E.2, `main.tex` lines 13151–13174. Charge K(H)/θ at
the actual height H. The endpoint controls the change in both
the projection term and the amount left at degree four.
-/

public section

namespace HarmonicMap

/-- The fourth-degree price and all higher even energies in (M.2). -/
theorem self_moment_two_tail {m H : ℝ} {n : ℕ → ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 0.243) (hH : H ≤ 0.995) (hn : ∀ j, 0 ≤ n j)
    (he : Summable (fun j => sphericalEigenvalue 6 j * n j)) :
    let K := 22.8 * H + 4.95 + 20.5 * m
    let θ := 0.60 + 0.82 * m
    selfMomentTail m n + K / θ * n 4 ≤
      (1 - m) * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * n (2 * i + 4)) + K * n 4 := by
  intro K θ
  obtain ⟨ht, ht', hk, -, hl⟩ := self_moment_two_rates hm hm'
  have hk' : K ≤ 27.636 + 20.5 * m := by unfold K; linarith only [hH]
  have hh : 1 - 1 / θ ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ ht).mpr (by simpa using ht'))
  have hc : 17.5 + 6 * m ≤ 36 * (1 - m) + K * (1 - 1 / θ) :=
    hk.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hk' hh))
  rw [mul_sub K, mul_one, ← mul_div_assoc, mul_one] at hc
  have hs : 0 ≤ ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 6) * n (2 * i + 6) := by
    apply tsum_nonneg
    intro i
    refine mul_nonneg ?_ (hn _)
    unfold sphericalEigenvalue
    exact mul_nonneg (Nat.cast_nonneg _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
  unfold selfMomentTail
  rw [self_g_twelve_odd_step he 4,
    show sphericalEigenvalue 6 4 = 36 by norm_num [sphericalEigenvalue]]
  linarith only [mul_le_mul_of_nonneg_right hc (hn 4), mul_le_mul_of_nonneg_right hl hs]

/-- The scaled price of the degree-four projection at the worst height. -/
theorem self_moment_two_price {H m n P : ℝ} (hH : 0.9045 ≤ H) (hH' : H ≤ 0.995)
    (hm : 0 ≤ m) (hm' : m ≤ 0.243) (hn : 0 ≤ n) (hp : P ≤ 293 * n) :
    let K := 22.8 * H + 4.95 + 20.5 * m
    let θ := 0.60 + 0.82 * m
    9.8563 * n - θ * (P / (27.636 + 20.5 * m)) ≤
      (8 + 1.9 * (10.927 - 10 * H)) * n - P / (K / θ) := by
  intro K θ
  obtain ⟨ht, ht', -⟩ := self_moment_two_rates hm hm'
  have hp' : θ * P ≤ 293 * n :=
    (mul_le_mul_of_nonneg_left hp ht.le).trans (mul_le_of_le_one_left (by positivity) ht')
  have h := self_even_monotone hH hH' hm hn hp'
  rw [show (22.8 : ℝ) * 0.995 + 4.95 = 27.636 by norm_num] at h
  rw [div_div_eq_mul_div, mul_comm P θ, ← mul_div_assoc]
  exact h

end HarmonicMap
