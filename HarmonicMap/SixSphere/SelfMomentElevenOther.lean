module

public import HarmonicMap.Defs.SelfOdd
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mass of the two nontrace cubic centers

III.3E.6, `main.tex` lines 13502–13509. The traceless angular-one
shift and the orthogonal angular-three shift give a sum of squares
in the fourth-degree bound.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The nontrace portion in the coefficient F₄ of (M.11). -/
theorem self_moment_eleven_other (U F : Fin 6 → 𝓛) (B : Fin 6 → ℝ)
    (hU : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0) (hf : ∀ i j, ⟪U j, F i⟫ = 0)
    {D m h : ℝ} (hd : 0 < D) (hm : 0 ≤ m)
    (hB : (∑ i, B i ^ 2) ≤ 6 * 0.264 ^ 2 * m ^ 2)
    (hF : Real.sqrt (∑ i, ‖F i‖ ^ 2) / D ≤ m * h) :
    let C : Fin 7 → 𝓛 := Fin.lastCases 0 fun i =>
      (B i / Real.sqrt 6) • U i + D⁻¹ • F i
    Real.sqrt (selfOddMass C) ≤ m * Real.sqrt (0.264 ^ 2 + h ^ 2) := by
  intro C
  have he (i : Fin 6) :
      ‖C i.castSucc‖ ^ 2 = B i ^ 2 / 6 + D⁻¹ ^ 2 * ‖F i‖ ^ 2 := by
    have hu : ‖U i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hU, ite_eq_left rfl]
    simp only [C, Fin.lastCases_castSucc, norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, hf, mul_zero, add_zero, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hu, mul_one, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have h₀ : 0 ≤ ∑ i, ‖F i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hd.le) hF 2
  rw [div_pow, Real.sq_sqrt h₀, div_eq_inv_mul, ← inv_pow, mul_pow] at hs
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [selfOddMass, Fin.sum_univ_castSucc (n := 6)]
  have hL : C (Fin.last 6) = 0 := by simp only [C, Fin.lastCases_last]
  simp only [he, sum_add_distrib, ← sum_div, ← mul_sum, hL, norm_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [hs, hB]

end HarmonicMap
