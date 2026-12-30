module

public import HarmonicMap.Defs.SelfHTBlock
public import HarmonicMap.Defs.SelfWJ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two columns and the derivative cost for the cubic interaction

III.5B.3 of `main.tex`, (HT4)–(HT5). In each column the first argument
is the coefficient of J + M. The even case adds twice the coefficient
of the axial derivative to the last argument.
-/

public section

namespace HarmonicMap

/-- Express the block polynomials in the original coefficients of (2B.2). -/
theorem self_ht_arguments (odd : Bool) (p : ℕ) (r : ℝ) :
    let x := 1 - r ^ 2
    let k := 1 + 0.10 * x
    let mB := 63.75 * r * k * 0.74
    let mV := 63.75 * r * k * (-4.25)
    let hB := 14 * (8 + 1.5 * x) - (11 + 77.5 * x + 54 * x ^ 2) +
      (if odd then 0 else 2 * (13 + 6 * x))
    let hV : ℝ := 14 * 8 - (8 + 112 * x) + (if odd then 0 else 2 * 16)
    selfHTBlockB odd p r = selfHTBlock p (selfWJCoeffB r + mB) mB hB ∧
      selfHTBlockV odd p r = selfHTBlock p (selfWJCoeffV r + mV) mV hV := by
  dsimp only [selfHTBlockB, selfHTBlockV, selfWJCoeffB, selfWJCoeffV, selfWJD]
  constructor <;> congr 1 <;> first | ring1 | (cases odd <;> simp <;> ring)

/-- The derivative shift and the block reserve together cost at most 7.68σ/s. -/
theorem self_ht_cost_four {s x σ K d : ℝ} (hs : 0 < s) (_hs' : s ≤ 1)
    (hx : x = 1 - s) (hσ : 0 ≤ σ) (_hK : 0 < K) (_hd : 0 ≤ d)
    (hq : d ^ 2 ≤ 31.7 * σ * x) :
    d ^ 2 / 2.5 ≤ 3.17 * σ / s ∧
      K + 4.5 * σ / s + d ^ 2 / 2.5 ≤ K + 7.68 * σ / s := by
  subst x
  have h : d ^ 2 / 2.5 ≤ 3.17 * σ / s := by
    apply (le_div_iff₀ hs).mpr
    rw [show d ^ 2 / 2.5 = 0.4 * d ^ 2 by ring]
    linarith only [mul_le_mul_of_nonneg_right hq hs.le,
      mul_nonneg hσ (sq_nonneg (s - 1 / 2))]
  refine ⟨h, add_le_add le_rfl h |>.trans ?_⟩
  rw [add_assoc, ← add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hσ]) hs.le)

end HarmonicMap
