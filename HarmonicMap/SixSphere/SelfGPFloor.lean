module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lower bounds for the two odd coefficients

III.4A.5, `main.tex` lines 13996–14040. After clearing the
positive denominator the moment comparison is affine in the
spread parameter. Complete the two endpoint squares directly.
-/

public section

namespace HarmonicMap

private theorem gp_ratio {R g p : ℝ} (hR : 0 ≤ R) (h : R ≤ 1.03 * g)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    3.69 + 0.95 * p ≤ 10 / (1 + 5.5 * R) + (2.4 + 1.68 * p) * g := by
  have hw : 0 < 1 + 5.5 * R := by positivity
  have h₀ : 3.69 ≤ 10 / (1 + 5.5 * R) + 2.4 * g := by
    have hs : 3.69 ≤ 10 / (1 + 5.5 * R) + 2.4 * R / 1.03 := by
      field_simp
      linarith only [sq_nonneg (26.4 * R + (2.4 - 5.5 * 3.69 * 1.03))]
    apply hs.trans
    exact add_le_add le_rfl ((div_le_iff₀ (by norm_num)).mpr (by linarith only [h]))
  have h₁ : 4.64 ≤ 10 / (1 + 5.5 * R) + 4.08 * g := by
    have hs : 4.64 ≤ 10 / (1 + 5.5 * R) + 4.08 * R / 1.03 := by
      field_simp
      linarith only [sq_nonneg (44.88 * R + (4.08 - 5.5 * 4.64 * 1.03))]
    apply hs.trans
    exact add_le_add le_rfl ((div_le_iff₀ (by norm_num)).mpr (by linarith only [h]))
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left h₁ hp]

private theorem gp_trial {m p g R L : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : (0.28064 - 0.0365 * p) * p ≤ m) (hm' : m < 1)
    (hg : 0 ≤ g) (hR : 0 ≤ R) (hL : 0 ≤ L) :
    (1 + 0.28 * p) * (g + (0.05 + 0.19 * p ^ 2) + 0.08 * L) ≤
      (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L)) / (1 - m) := by
  have h : (1 + 0.28 * p) * (1 - m) ≤ 1 := by
    have ht := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 + 0.28 * p)
    linarith only [ht, hp, sq_nonneg p, mul_le_mul_of_nonneg_right hp' (sq_nonneg p)]
  apply (le_div_iff₀ (by linarith : 0 < 1 - m)).mpr
  linarith only [hR, mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ g + (0.05 + 0.19 * p ^ 2) + 0.08 * L)]

/-- Both endpoint comparisons for (WH19), including the cap on the trial parameter. -/
theorem self_gp_floor {m p g R S l σ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : (0.28064 - 0.0365 * p) * p ≤ m) (hm' : m < 1)
    (hg : 0 ≤ g) (hR : 0 ≤ R) (hS : 0 ≤ S) (h : S ≤ 1.03 * g)
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hσ : σ ≤ 0.60 * g) :
    let t := (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + 10 * l)) / (1 - m)
    let E := min 20 (2.625 + 10 / (1 + 5.5 * S) - 26.25 * l + 6 * (t - σ))
    let E₀ := 4.46 + 1.15 * p + 1.14 * p ^ 2
    E₀ ≤ E ∧ 1.9 * E₀ + 2.625 ≤ 1.9 * E + 26.25 * l := by
  intro t E E₀
  have ht := gp_trial hp hp' hm hm' hg hR (by positivity : 0 ≤ 10 * l)
  have hr := gp_ratio hS h hp hp'
  have hh : E₀ + 2 * (1 - 10 * l) ≤ E := by
    unfold E E₀ t
    refine le_min ?_ ?_
    · nlinarith only [hl, hp, hp']
    · linarith only [ht, hr, hσ, hl', hp, pow_nonneg hp 3,
        mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hl')]
  constructor <;> linarith only [hh, hl']

end HarmonicMap
