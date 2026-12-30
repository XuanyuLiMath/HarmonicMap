module

public import HarmonicMap.Defs.SelfLD
public import HarmonicMap.SixSphere.SelfLCWeight
public import HarmonicMap.SixSphere.SelfLBLift
public import HarmonicMap.SixSphere.SelfLBMaps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The three symmetric rows of the varying source

III.6A.5 of `main.tex`. Absorb the normalization −3√3 in the
multiplier and in its derivative. Apply the two normalized lowering
identities to obtain all six rows of (6A.3).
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

private theorem ld_inverse : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
  have h : Real.sqrt 3 ≠ 0 := by positivity
  rw [← one_div, div_eq_div_iff h (by norm_num), Real.mul_self_sqrt (by norm_num), one_mul]

private theorem ld_coefficients (U M H L : 𝔽) (c : ℝ) :
    let n := -3 * Real.sqrt 3 * c
    let A := (-3 * Real.sqrt 3) • L
    selfLBCoeffA U M H c L =
        U - H + (n / 45) • (U + (20 : ℝ) • M) + (1 / 5 : ℝ) • A ∧
      selfLBCoeffB U M H c L =
        U - (3 : ℝ) • M + (2 : ℝ) • H - (n / 9) • (U + (5 : ℝ) • M) -
          (2 / 3 : ℝ) • A ∧
      selfLBCoeffD U M H c L = (1 + n) • U + (12 : ℝ) • M + (7 : ℝ) • H + A := by
  intro n A
  unfold n A selfLBCoeffA selfLBCoeffB selfLBCoeffD
  rw [_root_.mul_inv_rev, ld_inverse]
  exact ⟨by module, by module, by module⟩

/-- Algebraic form of the six rows for arbitrary derivative placement. -/
theorem self_ld_rows (h : ℝ) (S N : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hn : Nᵀ = -N) (U M H L : 𝔽) (t : ℝ) (y : 𝓑) :
    selfLBFull S N h U M H (selfLBGammaVar t) L y =
      selfLDRows h S N U M H ((-3 * Real.sqrt 3) • L) (selfLCNu t) y := by
  obtain ⟨ha, hb, hd⟩ := ld_coefficients U M H L (selfLBGammaVar t)
  rw [selfLBFull, selfLBSource, selfLDRows, (self_lc_weight t).1, ha, hb, hd,
    self_lb_lift_sym S hs ht, self_lb_lift_skew N hn]
  ring

end HarmonicMap
