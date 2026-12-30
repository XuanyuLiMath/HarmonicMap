module

public import HarmonicMap.SixSphere.SelfNTUnits
public import HarmonicMap.SixSphere.SelfNUNorm
public import HarmonicMap.SixSphere.SelfOCFiveOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp symmetric projection for two inputs

III.7D.3 of `main.tex`. Apply the exact trace-free bound
to each ordered product and keep the square root until the
two terms have been added.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- A single projected product with the exact squared coefficient. -/
theorem self_ob_single (b x : 𝔽) :
    ‖selfNTRead selfNTUnitR (fun T => selfNTDirect T b x)‖ ≤
      Real.sqrt (5 / 6) * ‖b‖ * ‖x‖ := by
  refine self_nt_sym _ (by positivity) ?_ ?_
  · intro X Y r
    simp only [selfNTDirect, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, real_inner_smul_left]
  · intro T ht hz
    rw [selfNTDirect, real_inner_comm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [self_oc_five_symm x b T ht hz,
      mul_le_mul_of_nonneg_right (self_oc_five_inner x b) (sq_nonneg ‖T‖)]

/-- The two inequalities (FI9) before division by the radial parameter. -/
theorem self_ob_nine (b v x y : 𝔽) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let T := selfNTRead selfNTUnitR (fun R => selfNTDirect R b x + selfNTDirect R v y)
    ‖T‖ ^ 2 ≤ 5 / 6 * (‖b‖ * ‖x‖ + ‖v‖ * ‖y‖) ^ 2 ∧
      5 / 6 * (‖b‖ * ‖x‖ + ‖v‖ * ‖y‖) ^ 2 ≤ g / 24 * (‖x‖ ^ 2 + ‖y‖ ^ 2 / 14) := by
  intro g T
  constructor
  · have h : ‖T‖ ≤ Real.sqrt (5 / 6) * (‖b‖ * ‖x‖ + ‖v‖ * ‖y‖) :=
      (self_nu_add (self_ob_single b x) (self_ob_single v y)).trans_eq (by ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)])
  · unfold g
    linarith only [sq_nonneg (‖b‖ * ‖y‖ - 14 * ‖v‖ * ‖x‖)]

end HarmonicMap
