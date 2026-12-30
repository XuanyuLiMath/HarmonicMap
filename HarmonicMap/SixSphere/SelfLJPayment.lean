module

public import HarmonicMap.Defs.SelfLJ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The remaining high-mean budget

III.6B.1 of `main.tex`. After the radial gap and (EV3),
condition (6B.2) leaves two amounts C and C₀. Completing the last
square costs exactly (6B.3).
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lj_square {M C : ℝ} (hm : 0 ≤ M) (hc : 0 < C) (Z : ℝ) :
    Real.sqrt M * Z ≤ C * M + Z ^ 2 / (4 * C) := by
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  have hs := sq_nonneg (2 * C * Real.sqrt M - Z)
  rw [sub_sq, mul_pow, Real.sq_sqrt hm] at hs
  linarith only [hs]

/-- The three high-mean bounds combined under the budget in (6B.2). -/
theorem self_lj_payment {a d q l R p τ C C₀ U H M E L J Z K T : ℝ}
    (hd : d ≤ a) (hc : 0 < C₀)
    (hb : C + C₀ ≤ 36 * (a - d) + 2.2 - q - 15.25 * l * R - 1.406 * p ^ 2 / τ)
    (h₁ : U ≤ C * M + H) (h₂ : |K| ≤ 1.406 * p ^ 2 / τ * M + τ * T)
    (h₃ : |L - J| ≤ Real.sqrt M * Z) (hg : 36 * M ≤ E) (hm : 0 ≤ M) :
    U + J - Z ^ 2 / (4 * C₀) - τ * T ≤
      (a - d) * E + (2.2 - q - 15.25 * l * R) * M + L + H + K := by
  linarith only [h₁, (abs_le.mp h₂).1, (abs_le.mp h₃).1, lj_square hm hc Z,
    mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hd), mul_le_mul_of_nonneg_right hb hm]

end HarmonicMap
