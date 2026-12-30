module

public import HarmonicMap.SixSphere.SelfMomentNineBound
public import HarmonicMap.SixSphere.SelfMomentNineGap
public import HarmonicMap.SixSphere.SelfMomentNineDirections
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adjacent-degree estimate in the prescribed directions

III.3E.5, `main.tex` lines 13373–13404. The skew gap changes
sign when the smaller index is odd. The operator bound uses
its absolute value and applies in either order.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Formula (M.9) for opposite-parity pairs of arbitrary harmonic fields. -/
theorem self_moment_nine (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : Fin 6 → ℝ)
    {i j k : ℕ} (hij : i = k ∧ j = k + 1 ∨ i = k + 1 ∧ j = k) (hk : 2 ≤ k)
    {U V : Fin 7 → 𝓛} (hU : ∀ r, U r ∈ sphericalHarmonic 6 i)
    (hV : ∀ r, V r ∈ sphericalHarmonic 6 j) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let T := Real.sqrt (∑ i, t i ^ 2)
    let X := Real.sqrt (∑ i, b i ^ 2)
    let g := sphericalEigenvalue 6 i - sphericalEigenvalue 6 j
    let a := (sphericalEigenvalue 6 i + sphericalEigenvalue 6 j - 20) / 2
    |selfMomentPair e g a t d U V| ≤
      ((2 * (k : ℝ) + 6) * T + ((k : ℝ) - 1) * ((k : ℝ) + 7) * X / 4) *
        Real.sqrt (selfOddMass U) * Real.sqrt (selfOddMass V) := by
  intro t d T X g a
  have hd : Real.sqrt (∑ i, d i ^ 2) = X / 2 := by
    simp only [d, mul_pow, ← mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_neg (by norm_num)]
    unfold X
    ring
  obtain ⟨hg, hg', ha⟩ := self_moment_nine_gap hij hk
  refine (self_moment_nine_bound e hg a t d (by omega) hU hV).trans ?_
  rw [hd, hg']
  unfold a T
  rw [ha]
  exact le_of_eq (by ring)

end HarmonicMap
