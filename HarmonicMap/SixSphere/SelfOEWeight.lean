module

public import HarmonicMap.Defs.SelfNY
public import HarmonicMap.SixSphere.SelfMNSymBlock
public import HarmonicMap.SixSphere.SelfNYK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weight and multiplier for the symmetric source

III.7D.3 and III.8.4 of `main.tex`. The reduced pivot from (FR3)
controls the weight. Keeping the quadratic dependence of the fifth
denominator on t gives the upper bound following (8.9).
-/

public section

namespace HarmonicMap

/-- Bounds on the weight and the fifth multiplier used in (FI24) and (8.9). -/
theorem self_oe_weight {t : ℝ} (ht : 0.05 ≤ t) (ht' : t ≤ 2.71) :
    let Z := selfNYZ t
    let k := selfNYK 0.885 Z t
    let Q := selfNYQ 0.885 Z t
    let w := t / (4 * Q)
    0 < Q ∧ 0 ≤ w ∧ w ≤ 0.025 ∧ 0.33 ≤ k ∧ k ≤ 0.71 ∧ 0.394 ≤ k ∧
      k ≤ 0.704 / (1 + 0.246 * t + 0.0147 * t ^ 2) := by
  intro Z k Q w
  have ht₀ : 0 < t := by linarith only [ht]
  have hD : 0 < selfNYD 0.885 Z t := (self_mn_sym_block ht ht').2.1
  have hQ : 10 * t < Q := (self_mn_sym_block ht ht').2.2
  have hQ₀ : 0 < Q := by linarith only [hQ, ht₀]
  obtain ⟨-, -, hc, hc', -, hr⟩ := self_mk_constants
  have hk : 0.394 ≤ k := by
    apply (le_div_iff₀ hD).mpr
    unfold selfNYD Z selfNYZ
    rw [mul_div_assoc]
    linarith only [hc, hr, ht', pow_le_pow_left₀ ht₀.le ht' 2]
  let P := 1 + 0.246 * t + 0.0147 * t ^ 2
  have hP : 0 < P := by unfold P; positivity
  have hk' : k ≤ 0.704 / P := by
    apply (div_le_div_iff₀ hD hP).mpr
    have hden : 47.25 + 11.68 * t + 0.70 * t ^ 2 ≤ selfNYD 0.885 Z t := self_ny_den t
    have hnum := mul_le_mul_of_nonneg_right hc'.le hP.le
    unfold P at hnum ⊢
    linarith only [hnum, hden, ht₀, sq_nonneg t]
  refine ⟨hQ₀, div_nonneg ht₀.le (by positivity), (div_le_iff₀ (by positivity)).mpr ?_,
    by linarith only [hk], hk'.trans ((div_le_iff₀ hP).mpr ?_), hk, hk'⟩
  · linarith only [hQ]
  · unfold P
    linarith only [ht₀, sq_nonneg t]

end HarmonicMap
