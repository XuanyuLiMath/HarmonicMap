module

public import HarmonicMap.SixSphere.SelfXOComparison
public import HarmonicMap.SixSphere.SelfXOPrices
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paying for the two weak remainders

III.4D.2 of `main.tex`. Rescale both linear forms by the square
root of the available moment budget. This puts both of the
completion costs into the same dual comparison.
-/

public section

namespace HarmonicMap

private theorem xo_charge {a ρ t χ d q : ℝ} (hc : 0 ≤ χ)
    (h : a ^ 2 = 4 * χ * (107.8 * (1 - t)) * ρ)
    (hρ : 0 < ρ) (hd : 0 < d) (hq : 107.8 * (1 - t) ≤ q * d) (x v : ℝ) :
    a * x * v ≤ d * x ^ 2 + χ * q * (Real.sqrt ρ * v) ^ 2 := by
  have h₀ : a ^ 2 ≤ 4 * d * (χ * (q * ρ)) := by
    linarith only [h, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hc) hρ.le]
  refine (self_xo_complete hd h₀ x v).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hρ.le]
  ring

/-- The two projected norm products are covered by the indicated share of (XY3a)
and the three χ-dependent losses of (XO). -/
theorem self_xo_weak {α R : ℝ} (hl : α ^ 2 ≤ 0.10)
    (hr : 0 ≤ R) (hr' : R < 1 - 1.63 * α ^ 2) (J u w X e η : ℝ) :
    let ρ := 1 - 1.63 * α ^ 2
    let t := R / ρ
    let χ := 62.5 ^ 2 * J ^ 2 / (4 * 107.8 * (ρ - R))
    let U := α * (u + 0.20 * X) + 0.369 * Real.sqrt R * w
    let V := 0.369 * Real.sqrt R * (u + 0.102 * X) + α * w
    62.5 * J * e * U + 62.5 * J * η * V ≤
      13.6 * (1 - t) * e ^ 2 + (7.324 - 2.17 * R) * η ^ 2 +
      2.2 * χ * u ^ 2 + 2.6 * χ * w ^ 2 + 0.30 * χ * X ^ 2 := by
  intro ρ t χ U V
  have hρ : 0 < ρ := hr.trans_lt hr'
  have ht : 0 ≤ t := div_nonneg hr hρ.le
  have ht' : t < 1 := (div_lt_one hρ).mpr hr'
  have hr₀ : R = ρ * t := (mul_div_cancel₀ R hρ.ne').symm
  have hρ' : ρ ≤ 1 := by unfold ρ; linarith only [sq_nonneg α]
  have hd : 0 < 4 * 107.8 * (ρ - R) := mul_pos (by norm_num) (sub_pos.mpr hr')
  have hc : 0 ≤ χ := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hd.le
  have ha : (62.5 * J) ^ 2 = 4 * χ * (107.8 * (1 - t)) * ρ := by
    have hj : χ * (4 * 107.8 * (ρ - R)) = 62.5 ^ 2 * J ^ 2 := div_mul_cancel₀ _ hd.ne'
    rw [hr₀] at hj
    linarith only [hj]
  obtain ⟨hp, he, hη⟩ := self_xo_prices hρ hρ' ht ht' hr₀
  have he' := xo_charge hc ha hρ (show 0 < 13.6 * (1 - t) by linarith only [ht']) he e U
  have hη' := xo_charge hc ha hρ hp hη η V
  let A := Real.sqrt ρ * α
  let B := Real.sqrt ρ * (0.369 * Real.sqrt R)
  have hA : A ^ 2 = α ^ 2 * ρ := by unfold A; rw [mul_pow, Real.sq_sqrt hρ.le, mul_comm]
  have hB : B ^ 2 = 0.369 ^ 2 * ρ ^ 2 * t := by
    unfold B
    rw [mul_pow, mul_pow, Real.sq_sqrt hρ.le, Real.sq_sqrt hr, hr₀]
    ring
  have hu : Real.sqrt ρ * U = A * (u + 0.20 * X) + B * w := by unfold U A B; ring
  have hv : Real.sqrt ρ * V = B * (u + 0.102 * X) + A * w := by unfold V A B; ring
  rw [hu] at he'
  rw [hv] at hη'
  have hg := self_xo_comparison (sq_nonneg α) hl ht ht'.le hA hB u w X
  dsimp only at hg
  linarith only [he', hη', mul_le_mul_of_nonneg_left hg hc]

end HarmonicMap
