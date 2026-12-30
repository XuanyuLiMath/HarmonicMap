module

public import HarmonicMap.SixSphere.SelfOddFull
import Mathlib.Tactic.Positivity

/-!
# Summability of the odd block

III.3B, `main.tex` lines 12142–12161. Finite mass and energy
suffice for convergence of the diagonal and adjacent terms.
The argument also works for components restricted by reflection.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_series_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →L[ℝ] E) (V W : ℕ → E) (hv : Summable (fun i => ‖V i‖ ^ 2))
    (hw : Summable (fun i => ‖W i‖ ^ 2)) :
    Summable (fun i => ⟪Q (V i), W i⟫) := by
  refine Summable.of_norm_bounded ((hv.add hw).mul_left (‖Q‖ / 2)) fun i => ?_
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg _)).trans ?_
  linarith only [mul_nonneg (norm_nonneg Q) (sq_nonneg (‖V i‖ - ‖W i‖))]

private theorem odd_series_factor (j : ℕ) :
    (16 * (2 * (j : ℝ) + 7) / 9) ^ 2 ≤ 160 * (1 + sphericalEigenvalue 6 j) := by
  unfold sphericalEigenvalue
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ)]

private theorem odd_series_row {V : ℕ → Fin 7 → 𝓛} (r : Fin 7)
    (hN : Summable (fun i => ∑ r, ‖V i r‖ ^ 2)) :
    Summable (fun i => ‖V i r‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i =>
    single_le_sum (f := fun k => ‖V i k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)) hN

private theorem odd_series_scaled {V : ℕ → Fin 7 → 𝓛} (r : Fin 7)
    (J : ℕ → ℕ) (hN : Summable (fun i => ∑ r, ‖V i r‖ ^ 2))
    (hE : Summable (fun i => sphericalEigenvalue 6 (J i) * ∑ r, ‖V i r‖ ^ 2)) :
    let h := fun i => 16 * (2 * (J i : ℝ) + 7) / 9
    Summable (fun i => ‖h i • V i r‖ ^ 2) := by
  intro h
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    ((hN.add hE).mul_left 160)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← one_add_mul, ← mul_assoc]
  have hs := odd_series_factor (J i)
  exact mul_le_mul hs
    (single_le_sum (f := fun k => ‖V i k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r))
    (sq_nonneg _) ((sq_nonneg _).trans hs)

private theorem odd_series_skew (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (b : Fin 7 → Fin 7 → ℝ) (h : ℕ → ℝ) (V : ℕ → Fin 7 → 𝓛)
    (hN : ∀ r, Summable (fun i => ‖V i r‖ ^ 2))
    (hH : ∀ r, Summable (fun i => ‖h i • V i r‖ ^ 2)) :
    Summable (fun i => ∑ r, ⟪selfREField e 0 b (h i) (V i) r, V (i + 1) r⟫) := by
  refine summable_sum fun r _ => ?_
  have hs (p) : Summable (fun i => -(b p r * ⟪sphereMul 6 (e r)
      (sphereMul 6 (e p) (h i • V i p)), V (i + 1) r⟫)) :=
    ((odd_series_inner ((sphereMul 6 (e r)).comp (sphereMul 6 (e p)))
      (fun i => h i • V i p) (fun i => V (i + 1) r) (hH p)
      ((summable_nat_add_iff 1).mpr (hN r))).mul_left (b p r)).neg
  refine (summable_sum (s := univ) fun p _ => hs p).congr fun i => ?_
  simp only [selfREField, selfRESkew, Pi.zero_apply, zero_smul, sum_const_zero, zero_sub,
    inner_neg_left, real_inner_smul_left, sum_inner, map_smul, mul_sum, sum_neg_distrib,
    mul_left_comm (b _ _) (h _)]

/-- Absolute convergence for an arbitrary sequence of degree indices. -/
theorem self_odd_series (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (w : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ)
    (J : ℕ → ℕ) (V : ℕ → Fin 7 → 𝓛)
    (hN : Summable (fun i => ∑ r, ‖V i r‖ ^ 2))
    (hE : Summable (fun i => sphericalEigenvalue 6 (J i) * ∑ r, ‖V i r‖ ^ 2)) :
    let Q := quadraticOp (fun r => sphereMul 6 (e r)) w
    let h := fun i => 16 * (2 * (J i : ℝ) + 7) / 9
    Summable (fun i => ∑ r, ⟪Q (V i r), V i r⟫) ∧
      Summable (fun i => ∑ r, ⟪selfREField e (Matrix.diagonal w) b (h i) (V i) r,
        V (i + 1) r⟫) := by
  intro Q h
  have hs (r) := odd_series_row r hN
  have ht (l : ℕ) : Summable (fun i => ∑ r, ⟪Q (V i r), V (i + l) r⟫) :=
    summable_sum fun r _ => odd_series_inner Q (fun i => V i r) (fun i => V (i + l) r)
      (hs r) ((summable_nat_add_iff l).mpr (hs r))
  refine ⟨ht 0, ((ht 1).add (odd_series_skew e b h V hs
    (fun r => odd_series_scaled r J hN hE))).congr fun i => ?_⟩
  exact (self_odd_separate e w b (h i) (V i) (V (i + 1))).symm

end HarmonicMap
