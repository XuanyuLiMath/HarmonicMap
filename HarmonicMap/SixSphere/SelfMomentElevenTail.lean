module

public import HarmonicMap.SixSphere.SelfMomentNine
public import HarmonicMap.SixSphere.SelfMomentElevenTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular degree three in the quadratic coefficient

III.3E.6, `main.tex` lines 13558–13563. Apply (M.9) to the angular
degree-three source of (M.6), keeping X and V separate in (M.11).
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The angular-three contribution to F₂, with the weak coordinate set to zero. -/
theorem self_moment_eleven_tail (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : Fin 6 → ℝ)
    (F : Fin 6 → 𝓛) (h₃ : ∀ i, F i ∈ sphericalHarmonic 6 3)
    {D m h : ℝ} (hd : 0 < D) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (hF : Real.sqrt (∑ i, ‖F i‖ ^ 2) / D ≤ m * h)
    {Q : Fin 7 → 𝓛} (hQ : ∀ r, Q r ∈ sphericalHarmonic 6 2) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let X := Real.sqrt (∑ i, b i ^ 2)
    let V := Real.sqrt (∑ i, v i ^ 2)
    let W : Fin 7 → 𝓛 := Fin.lastCases 0 fun i => D⁻¹ • F i
    |selfMomentPair e (-10) 9 t d Q W| ≤
      (8.25 * X + 80 * V) * m * h * Real.sqrt (selfOddMass Q) := by
  intro t d X V W
  have hW (r) : W r ∈ sphericalHarmonic 6 3 := by
    induction r using Fin.lastCases with
    | last =>
      rw [show W (Fin.last 6) = 0 by simp only [W, Fin.lastCases_last]]
      exact Submodule.zero_mem _
    | cast i =>
      simp only [W, Fin.lastCases_castSucc]
      exact Submodule.smul_mem _ _ (h₃ i)
  have hw : Real.sqrt (selfOddMass W) ≤ m * h := by
    rw [selfOddMass, Fin.sum_univ_castSucc (n := 6)]
    simp only [W, Fin.lastCases_castSucc, Fin.lastCases_last, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, ← mul_sum, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hd.le), ← div_eq_inv_mul]
    exact hF
  let T := Real.sqrt (∑ i, t i ^ 2)
  have ht : T ≤ 0.6 * X + 8 * V :=
    self_moment_eleven_triangle b v (by norm_num) (by norm_num)
  have hl : 10 * T + 9 * X / 4 ≤ 8.25 * X + 80 * V := by linarith only [ht]
  have hp : |selfMomentPair e (-10) 9 t d Q W| ≤
      (10 * T + 9 * X / 4) * Real.sqrt (selfOddMass Q) * Real.sqrt (selfOddMass W) := by
    have hQW := self_moment_nine e b v (i := 2) (j := 3) (k := 2)
      (.inl ⟨rfl, rfl⟩) le_rfl hQ hW
    norm_num [sphericalEigenvalue, t, d, T, X] at hQW ⊢
    exact hQW
  have hn : 0 ≤ (10 * T + 9 * X / 4) * Real.sqrt (selfOddMass Q) := by
    unfold T X
    positivity
  refine hp.trans ((mul_le_mul_of_nonneg_left hw hn).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))
    (mul_nonneg hm hh)).trans_eq ?_
  ring

end HarmonicMap
