module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import HarmonicMap.SixSphere.SelfOddPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two input directions in the quadratic source

III.6B.3 of `main.tex`, (6B.4). Pair the input weights with the
dual column weights. For the tangential output the same estimate
applies in the finite ℓ² sum of the six angular spaces.
-/

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

variable {E : Type*} [NormedAddCommGroup E]

/-- The weighted two-column estimate for a normed output. -/
theorem self_lu_columns (b v : 𝔽) (p q : E) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : ‖p‖ ^ 2 ≤ A * ‖b‖ ^ 2) (hq : ‖q‖ ^ 2 ≤ B * ‖v‖ ^ 2) :
    ‖p + q‖ ^ 2 ≤ (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) * (A / 20 + B / 280) := by
  have h : 2 * (‖p‖ * ‖q‖) ≤ B / 14 * ‖b‖ ^ 2 + 14 * A * ‖v‖ ^ 2 := by
    apply self_odd_young (by positivity) (by positivity)
    rw [mul_pow]
    refine (mul_le_mul hp hq (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q) 2).trans ?_
  linarith only [hp, hq, h]

/-- The tangential output uses the sum of the six squared coordinate norms. -/
theorem self_lu_sum (b v : 𝔽) (p q : Fin 6 → E) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : (∑ i, ‖p i‖ ^ 2) ≤ A * ‖b‖ ^ 2) (hq : (∑ i, ‖q i‖ ^ 2) ≤ B * ‖v‖ ^ 2) :
    (∑ i, ‖p i + q i‖ ^ 2) ≤ (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) * (A / 20 + B / 280) := by
  let L : (Fin 6 → E) → PiLp 2 (fun _ : Fin 6 => E) := WithLp.toLp 2
  have hn (x : Fin 6 → E) : ‖L x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ (L x)
  have h := self_lu_columns b v (L p) (L q) ha hb ((hn p).trans_le hp) ((hn q).trans_le hq)
  rw [PiLp.norm_sq_eq_of_L2] at h
  exact h

end HarmonicMap
