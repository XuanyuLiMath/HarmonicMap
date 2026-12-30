module

public import HarmonicMap.Defs.SelfWRWeight
import HarmonicMap.SixSphere.SelfTrialConstants
import Mathlib.Tactic.Linarith

/-!
# Initial potentials of the unshifted cubic

III.5B.4 of `main.tex`, lines 16914–16931. Subtract the charges on
the lowering and complementary components separately, before using
the radial improvements in (HT4) and (RE11).
-/

public section

namespace HarmonicMap

/-- Trial coefficients at squared height x, after spending 2.5 on the derivative. -/
theorem self_ht_cubic_coefficients {x : ℝ} (hx : x ≤ 1) :
    let s := 1 - x
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    5.815 + 7.98 * s ≤ A ∧ 3.85 ≤ selfWRBc + 1.14 * s - 2.5 := by
  intro s A
  obtain ⟨hb, -, ha, -⟩ := self_trial_constants x
  constructor
  · unfold A s
    linarith only [ha]
  · unfold selfWRBc s
    linarith only [hb, hx]

/-- The two cubic potentials after reserving the respective angular squares in (5A.2). -/
theorem self_ht_cubic_input {r A : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 5.815 + 7.98 * r ^ 2 ≤ A) :
    let s := r ^ 2
    let x := 1 - s
    let κ := 1 + 0.10 * x
    let lam := 5.1 * κ ^ 2 - 4.5 * 0.68 * κ
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let D₀ := r * (39.6812 - 9.8865 * x)
    let VL := 83.52 + 132.74 * s - 192.545 * r - 9.887 * r ^ 3
    let VZ := 60.87 + 133.80 * s - 142.545 * r - 9.887 * r ^ 3
    VL ≤ 16 * A + 2 * lam - D₀ + V₀ / 4 - (162.75 * r + 15.13) ∧
      VZ ≤ 16 * A - 8 * lam - D₀ - (112.75 * r + 9.73) := by
  intro s x κ lam V₀ D₀ VL VZ
  have hs : r ^ 2 ≤ 1 := pow_le_one₀ hr hr'
  have h₄ := mul_le_mul_of_nonneg_left hs (sq_nonneg r)
  have h₆ := mul_le_mul_of_nonneg_left hs (sq_nonneg (r ^ 2))
  constructor
  · unfold VL V₀ D₀ lam κ x s
    linarith only [ha, hr, sq_nonneg r, pow_nonneg hr 3, h₄, h₆]
  · unfold VZ D₀ lam κ x s
    linarith only [ha, hr, pow_nonneg hr 3, h₄]

end HarmonicMap
