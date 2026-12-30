module

public import HarmonicMap.SixSphere.SelfMomentTwoTail

/-!
# The even series with the moment reserve

III.3E.2, `main.tex` lines 13134–13176. Use (RE8) with
the fractional projection cost and collect the series at zero and two.
-/

public section

namespace HarmonicMap

/-- Retain the degree-four remainder in the even comparison. -/
theorem self_moment_two_reduction {n M C : ℕ → ℝ} (H m θ W pair P : ℝ)
    (hH : 0.9045 ≤ H) (hH' : H ≤ 0.995) (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hn : ∀ j, 0 ≤ n j) (he : Summable (fun j => sphericalEigenvalue 6 j * n j))
    (hW : 0 ≤ W) (sM : Summable M) (sC : Summable C) (hM : M 0 = 0)
    (hP : P ≤ 293 * n 2)
    (hpair :
      let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
      let K := (22.8 * H + 4.95 + 20.5 * m) / (0.60 + 0.82 * m)
      2 * (J * pair + C 2) ≤ P / K + K * n 4)
    (ht : (1 - m) * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * n (2 * i + 4)) +
      (22.8 * H + 4.95 + 20.5 * m) * n 4 ≤
      (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
      1.9 * ((12 * H + 10.5) * n 4 + (42 * H + 5.5) * n 6 +
        (∑' i : ℕ, (0.92 * sphericalEigenvalue 6 (2 * i + 8) - 33) * n (2 * i + 8)) -
        12.51 * Real.sqrt (n 4 * n 6) - 10 * Real.sqrt (n 6 * n 8) -
        0.18 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) *
        Real.sqrt (n (2 * i + 8) * n (2 * i + 8 + 2)))) -
      (∑' i : ℕ, M (2 * i + 4)) - 2 * (∑' i : ℕ, C (2 * i + 4))) :
    selfMomentTail m n +
      (9.8563 * n 2 + 12.293 * (θ * n 2 - W) + 14.295 * W -
        M 2 - (0.60 + 0.82 * m) * (P / (27.636 + 20.5 * m))) - 2 * C 0 ≤
      8 * n 2 + (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
        1.9 * selfDECost H θ W pair n - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i)) := by
  have hh := self_moment_two_price hH hH' hm hm' (hn 2) hP
  have h₄ := self_moment_two_tail hm hm' hH' hn he
  have split {F : ℕ → ℝ} (h : Summable F) :
      (∑' i : ℕ, F (2 * i)) = F 0 + F 2 + ∑' i : ℕ, F (2 * i + 4) := by
    simpa only [Nat.add_zero, Nat.zero_add] using self_even_two_terms h 0
  rw [split sM, split sC, hM]
  unfold selfDECost
  dsimp only at hpair hh h₄ ⊢
  linarith only [ht, hh, hpair, hW, h₄]

end HarmonicMap
