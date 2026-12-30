module

public import HarmonicMap.SixSphere.SelfMomentTwoRow
import Mathlib.Tactic.Linarith

/-!
# The uncharged form in (M.2)

III.3E.2, `main.tex` lines 13151–13198. Combine the rowwise
diagonal interaction by Cauchy–Schwarz and enlarge the last
factor to the full norm of the strong trace-free block.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem moment_two_sum (a d o b : Fin 7 → ℝ) (hD : ∀ r, 0 ≤ d r)
    (A B C : ℝ) (hC : 0 ≤ C)
    (h : ∀ r, A * (42 * a r ^ 2) + B * d r -
        C * (Real.sqrt 42 * |a r|) * Real.sqrt (d r) + B * o r ≤ b r) :
    A * (∑ r, 42 * a r ^ 2) + B * (∑ r, d r) -
      C * Real.sqrt (∑ r, 42 * a r ^ 2) * Real.sqrt (∑ r, d r) + B * (∑ r, o r) ≤
      (∑ r, b r) := by
  have ht := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun r => Real.sqrt 42 * |a r|) (fun r => Real.sqrt (d r))
  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 42), sq_abs,
    Real.sq_sqrt (hD _)] at ht
  have hh := sum_le_sum (s := univ) fun r _ => h r
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum _ _ A, ← mul_sum _ _ B,
    ← mul_sum _ _ C,
    mul_assoc C] at hh
  rw [mul_assoc C]
  exact le_trans (add_le_add (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left ht hC)) le_rfl) hh

/-- The bound for (3C.1) before paying for its degree-four projection. -/
theorem self_moment_two_base (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let m := Real.sqrt v
    let F := selfEvenCore e V
    let P := Real.sqrt (∑ r, 42 * (selfEvenAxis e V r) ^ 2)
    let Q := Real.sqrt (selfEvenDiagSq F + selfEvenOffSq F)
    (8.916 + 10.24 * ℓ) * P ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 -
      15.4 * m * P * Q ≤ ∑ r, selfEvenBase e x (V r) := by
  intro ℓ v m F P Q
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hp : 0 ≤ ∑ r, 42 * selfEvenAxis e V r ^ 2 := by positivity
  have hd : 0 ≤ selfEvenDiagSq F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ho : 0 ≤ selfEvenOffSq F :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hq : Real.sqrt (selfEvenDiagSq F) ≤ Q :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right ho)
  have h := moment_two_sum (selfEvenAxis e V) (fun r => ∑ i, F r i i ^ 2)
    (fun r => ∑ i, ∑ j ∈ univ.erase i, F r i j ^ 2)
    (fun r => selfEvenBase e x (V r))
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (8.916 + 10.24 * ℓ) (23.4 - 51.1 * m) (15.4 * m) (by positivity)
    (self_moment_two_row e V hV hz hs hl₀ hl hv hv')
  refine le_trans ?_ h
  change _ ≤ (8.916 + 10.24 * ℓ) * (∑ r, 42 * (selfEvenAxis e V r) ^ 2) +
    (23.4 - 51.1 * m) * selfEvenDiagSq F - 15.4 * m * P * Real.sqrt (selfEvenDiagSq F) +
    (23.4 - 51.1 * m) * selfEvenOffSq F
  rw [show P ^ 2 = _ from Real.sq_sqrt hp, show Q ^ 2 = _ from Real.sq_sqrt (add_nonneg hd ho)]
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  linarith only [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 15.4 * m * P)]

end HarmonicMap
