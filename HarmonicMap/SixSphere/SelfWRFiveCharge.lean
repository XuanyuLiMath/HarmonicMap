module

public import HarmonicMap.SixSphere.SelfWRFivePrice
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The even weak inequality after the three estimates

III.4B.1, `main.tex` lines 14195–14219. Use squared pairings
directly, including when the even remainder vanishes.
-/

public section

namespace HarmonicMap

private theorem five_abs {A U E : ℝ} (hu : 0 ≤ U) (ha : A ^ 2 ≤ U * E) :
    |A| ≤ Real.sqrt U * Real.sqrt E := by
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul hu] using Real.sqrt_le_sqrt ha

/-- The scalar combination in (WR5), with S the part without integrals. -/
theorem self_wr_five_charge (b v h₀ R E A B S P L I T G : ℝ) :
    let Y := 10 * v
    0.405 * b ^ 2 + 39.8 * v ^ 2 + 1.385 * b ^ 2 - 0.578 * b * Y + 0.645 * Y ^ 2 ≤
      S + 2 * (1 - h₀) * I →
    0 ≤ h₀ → h₀ ≤ 0.021 → 0 ≤ E →
    A ^ 2 ≤ (0.38 * b ^ 2 + 0.04 * Y ^ 2) * E →
    B ^ 2 ≤ (0.07 * b ^ 2 + 0.215 * Y ^ 2) * E →
    L ≤ 1.229 * b ^ 2 - 0.578 * b * Y + 0.504 * Y ^ 2 + 2 * B +
      (5.33 + 2.17 * R) * E + 14 * R * P →
    2 * (1 - h₀) * I + 2 * (1 - h₀) * A - L = 2 * T - G →
    0.405 * b ^ 2 + 39.8 * v ^ 2 + (18.57 - 2.17 * R) * E - 14 * R * P ≤
      S + 28.9 * E + 2 * T - G := by
  intro Y hJ hh hh' he ha hb hl ht
  have hu : 0 ≤ 0.38 * b ^ 2 + 0.04 * Y ^ 2 := by positivity
  have hv : 0 ≤ 0.07 * b ^ 2 + 0.215 * Y ^ 2 := by positivity
  have h := self_wr_five_price b v h₀ R (Real.sqrt E) _ _ A B _ P L hJ hh hh'
    (Real.sq_sqrt hu).le (Real.sq_sqrt hv).le (five_abs hu ha) (five_abs hv hb)
    (by rw [Real.sq_sqrt he]; exact hl)
  rw [Real.sq_sqrt he] at h
  linarith only [h, ht]

end HarmonicMap
