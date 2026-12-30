module

public import HarmonicMap.SixSphere.SelfZC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First projection in one direction for (G12)

III.1.20, `main.tex` lines 9085–9107. Apply (ZC) at the minimum
adjusted slope, using the lower bound on the signed trial entries.
-/

public section

namespace HarmonicMap

/-- The three projection costs in one direction of the (G12) trial. -/
theorem self_g_twelve_zc (m d z : ℝ)
    {p : ℝ} (hp : -0.0077 ≤ p) :
    let β : ℝ := 0.4
    let a : ℝ := 0.57
    let b : ℝ := 0.43
    let k : ℝ := 251 / 171
    let c : ℝ := 1.58
    let Df : ℝ := 61.5
    let Tf := 70 * a - 15.75 * b + 37.5 * c
    let K := 3.5 * a + 15.75 * b
    let KZ := 3.5 + 15.75 * k
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let D' := 1 * ((110 * L + 5 * J) / 7)
    (-(11.06 - 26.25 * L) * d ^ 2 - 12.1 * z ^ 2 - 14.7 * |z| * |d|) ≤
      β * ((Tf + 73.5 * p) * m + K * d + KZ * z) ^ 2 / Df -
        β * 31.25 * c ^ 2 * m ^ 2 - 35 * L * m ^ 2 - D' * (d - m) ^ 2 := by
  intro β a b k c Df Tf K KZ L J D'
  let B := β / Df
  let C := β * 31.25 * c ^ 2 + 35 * L + D'
  let T := Tf - 73.5 * 0.0077
  have hE : |K * d + KZ * z| ≤ K * |d| + KZ * |z| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ K by unfold K a b; norm_num),
      abs_of_nonneg (show 0 ≤ KZ by unfold KZ k; norm_num)]
  have ht : T ≤ Tf + 73.5 * p := by unfold T; linarith only [hp]
  have hconst : 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D' ∧ 0 ≤ T ∧ 0 < B * T ^ 2 - C := by
    unfold B C T Tf D' L J Df c a b β
    norm_num
  obtain ⟨hB, hC, hD, hT, hA⟩ := hconst
  refine le_trans ?_ ((self_zc_monotone hB hC hD hT ht hA hE m d).trans_eq ?_)
  · unfold B C T Tf K KZ D' L J Df c k a b β
    norm_num
    ring_nf
    rw [sq_abs, sq_abs]
    linarith only [sq_nonneg d, sq_nonneg z, mul_nonneg (abs_nonneg d) (abs_nonneg z)]
  · unfold B C
    ring

end HarmonicMap
