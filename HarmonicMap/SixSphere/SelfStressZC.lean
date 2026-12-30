module

public import HarmonicMap.SixSphere.SelfZC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection in a single stress direction

In III.1.16, `main.tex` lines 8305–8321, (ZC) is applied at the
lower bound for the adjusted slope. The loss accounts for negative
values of the diagonal correction in both rows.
-/

public section

namespace HarmonicMap

/-- The three projection costs in each row of the full stress variation. -/
theorem self_stress_zc (m d z : ℝ)
    {β α ε DF E F : ℝ}
    (hr : (β = 0.425 ∧ α = 0.90 ∧ ε = 0.015 ∧ DF = 9.96 ∧ E = 11.4 ∧ F = 12.2) ∨
          (β = 0.48 ∧ α = 0.72 ∧ ε = 0.020 ∧ DF = 10.1 ∧ E = 13 ∧ F = 13))
    {p : ℝ} (hp : -ε ≤ p) :
    let a : ℝ := 0.60
    let b : ℝ := 0.40
    let k : ℝ := 14 / 9
    let c : ℝ := 1.55
    let Df : ℝ := 61.5
    let Tf := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let KZ := 3.5 + 15.75 * k
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let D' := α * ((110 * L + 5 * J) / 7)
    (-(DF - 26.25 * L) * d ^ 2 - E * z ^ 2 - F * |z| * |d|) ≤
      β * ((Tf + 73.5 * p) * m + K * d + KZ * z) ^ 2 / Df -
        β * 31.25 * c ^ 2 * m ^ 2 - 35 * L * m ^ 2 - D' * (d - m) ^ 2 := by
  intro a b k c Df Tf K KZ L J D'
  let B := β / Df
  let C := β * 31.25 * c ^ 2 + 35 * L + D'
  let T := Tf - 73.5 * ε
  have hE : |K * d + KZ * z| ≤ K * |d| + KZ * |z| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ K by unfold K a b; norm_num),
      abs_of_nonneg (show 0 ≤ KZ by unfold KZ k; norm_num)]
  have ht : T ≤ Tf + 73.5 * p := by unfold T; linarith only [hp]
  have hconst : 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D' ∧ 0 ≤ T ∧ 0 < B * T ^ 2 - C := by
    unfold B C T Tf D' L J Df c a b
    rcases hr with ⟨rfl, rfl, rfl, -, -, -⟩ | ⟨rfl, rfl, rfl, -, -, -⟩ <;> norm_num
  obtain ⟨hB, hC, hD, hT, hA⟩ := hconst
  refine le_trans ?_ ((self_zc_monotone hB hC hD hT ht hA hE m d).trans_eq ?_)
  · unfold B C T Tf K KZ D' L J Df c k a b
    rcases hr with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      norm_num
      ring_nf
      rw [sq_abs, sq_abs]
      linarith only [sq_nonneg d, sq_nonneg z, mul_nonneg (abs_nonneg d) (abs_nonneg z)]
  · unfold B C
    ring

end HarmonicMap
