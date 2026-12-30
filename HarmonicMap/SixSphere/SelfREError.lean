module

public import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The cubic error terms in (RE14)

III.3A.3, `main.tex` lines 12097–12139. The reference moment controls
the normalized variance. A lower bound on the squared average then
controls the error from the orthogonal projection in (RE13).
-/

public section

namespace HarmonicMap

/-- Bounds on the strong-axis variance and squared average used in (RE14). -/
theorem self_re_n_bounds {s p V n ℓ S : ℝ} (hs : 0.957 ≤ s) (hs' : s ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : ℓ ≤ 0.10)
    (hV : V = (7 * (75 * Real.pi / 256) ^ 2 / 6) * (6.85 * p / 52) ^ 2)
    (hn : n = 7 * V / s) (hS : S ^ 2 = 36 * ((7 - ℓ) / 6) - 6 * n) :
    0.11998 * p ^ 2 ≤ n ∧ n ≤ 0.1255 * p ^ 2 ∧ 1.129 < (S / 6) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := self_radial_reference_bounds
  have h₀ : 0 < s := by linarith only [hs]
  have h₁ : 0.11998 * p ^ 2 ≤ n := by
    have h := pow_le_pow_left₀ (by norm_num) hlo.le 2
    rw [hn, le_div_iff₀ h₀, hV]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg p),
      mul_le_mul_of_nonneg_right hs' (sq_nonneg p), sq_nonneg p]
  have h₂ : n ≤ 0.1255 * p ^ 2 := by
    have h := pow_le_pow_left₀ (by linarith only [hlo]) hhi.le 2
    rw [hn, div_le_iff₀ h₀, hV]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg p),
      mul_le_mul_of_nonneg_right hs (sq_nonneg p), sq_nonneg p]
  refine ⟨h₁, h₂, ?_⟩
  rw [div_pow, hS]
  linarith only [h₂, hl, pow_le_pow_left₀ hp hp' 2]

/-- In (RE13) the two correction terms cost at most 6.72 times the squared parameter. -/
theorem self_re_error {ℓ v s p n S ε Λ η m : ℝ}
    (hl : 0 ≤ ℓ) (hv : 0 ≤ v) (hs : 0 ≤ s) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hn : 0 ≤ n) (hn' : n ≤ 0.1255 * p ^ 2) (hS : 1.129 ≤ (S / 6) ^ 2)
    (he : ε ≤ 11 / 18 * n) (hL : Λ ≤ 5 / (6 * (S / 6) ^ 2) * n ^ 2)
    (hm : m = 2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ)) :
    m ≤ s * v * (0.708 - 1932 / 693 * η + 6.72 * p ^ 2) := by
  have hq : 5 / (6 * (S / 6) ^ 2) ≤ 3 / 4 := by
    rw [div_le_iff₀ (by linarith only [hS] : 0 < 6 * (S / 6) ^ 2)]
    linarith only [hS]
  have hΛ := hL.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg n))
  have hn₀ : n ≤ 0.1255 := by linarith only [hn', pow_le_pow_left₀ hp hp' 2]
  rw [hm, mul_assoc, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hs hv)
  linarith only [hl, he, hΛ, hn', mul_le_mul_of_nonneg_right hn₀ hn, sq_nonneg p]

end HarmonicMap
