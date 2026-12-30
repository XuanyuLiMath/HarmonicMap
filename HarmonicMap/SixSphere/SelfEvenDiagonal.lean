module

public import HarmonicMap.SixSphere.SelfREWeight
import HarmonicMap.SixSphere.SelfOddBand
import HarmonicMap.Sphere.DirStep
import HarmonicMap.Analysis.QuadraticLadder
import Mathlib.Tactic.Linarith

/-!
# The scalar multiplier on round degree four

III.3C.1, `main.tex` lines 12429–12469. The trace vanishes in the
quadratic ladder identity. Bounding each remaining weight and summing
the lowering norms gives the factor 8/15 in (RE8).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_diagonal_scalar {q w p n : ℝ}
    (h : (2 * 3 + 6 + 3) * q = (4 * 3 + 2 * 6 + 2) * w)
    (hn : (2 * 3 + 6 + 1) * p = (3 + 1) * n) (hw : w ≤ 9.86 * p) :
    q ≤ 8 / 15 * 9.86 * n := by
  linarith only [h, hn, hw]

private theorem even_diagonal_slice (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (w : Fin 7 → ℝ) (hs : ∑ i, w i = 0) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 4) :
    (2 * 3 + 6 + 3) * ⟪quadraticOp (fun i => sphereMul 6 (e i)) w φ, φ⟫ =
      (4 * 3 + 2 * 6 + 2) * ∑ i, w i * ‖dirStep 6 3 (e i) φ‖ ^ 2 := by
  have h := inner_quadraticOp_self (d := 6)
    (fun i => sphere_harmonicLadder (d := 6) (e := e i) (e.orthonormal.norm_eq_one i))
    w 3 hφ
  push_cast at h
  have hz : (∑ i, w i) * ‖φ‖ ^ 2 = 0 := by rw [hs, zero_mul]
  simp only [dirStep, ContinuousLinearMap.comp_apply]
  linarith only [h, hz]

private theorem even_diagonal_bound (w p : Fin 7 → ℝ) (hw : ∀ i, w i ≤ 9.86) :
    ∑ i, w i * p i ^ 2 ≤ 9.86 * ∑ i, p i ^ 2 := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)

/-- Degree-four diagonal bound for the even tail of the rotation identity. -/
theorem self_even_diagonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {δ : Fin 6 → ℝ}
    (hs : ∑ i, δ i = 0) (hd : ∀ i, |δ i| < 0.587) (V : Fin 7 → 𝓛)
    (hV : ∀ r, V r ∈ sphericalHarmonic 6 4) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    (∑ r, ⟪Q (V r), V r⟫) ≤ (8 / 15 * 9.86) * ∑ r, ‖V r‖ ^ 2 := by
  intro Q
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  have h := even_diagonal_slice e (selfREWeight δ) (self_re_weight e hs).1 (hV r)
  have hn := (sum_normSq_dirStep (d := 6) e 3 (hV r)).1
  have hw := even_diagonal_bound (selfREWeight δ) (fun i => ‖dirStep 6 3 (e i) (V r)‖)
    (self_odd_weight hd)
  push_cast at hn
  exact even_diagonal_scalar h hn hw

end HarmonicMap
