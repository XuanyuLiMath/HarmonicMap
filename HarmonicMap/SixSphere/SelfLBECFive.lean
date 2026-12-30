module

public import HarmonicMap.Defs.SelfLBCoeff
public import HarmonicMap.SixSphere.SelfLBCubicRows
public import HarmonicMap.SixSphere.SelfLBMaps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Subtracting the cubic correction in (EC5)

III.6A.5 of `main.tex`. The cubic weight and its derivative are kept
independent, so the identity applies on either side of (6A.2).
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

private theorem lb_three : 3 * Real.sqrt 3 = 9 * (Real.sqrt 3)⁻¹ := by
  have h : Real.sqrt 3 ≠ 0 := by positivity
  rw [← div_eq_mul_inv, eq_div_iff h, mul_assoc, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The three signed sources of the symmetric input, with arbitrary cubic coefficient. -/
theorem self_lb_ec_five (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (J M H : 𝔽) (c : ℝ) (L : 𝔽) {y : 𝓑} (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    selfModeInteraction J (M - H) (M + H) (selfLBField S) y -
      selfModeInteraction (c • J) (c • M - L) (c • M + L) y (selfLBCubic S) =
      selfLBSource S (J + M) M H c L y := by
  obtain ⟨A, B, D, _, ha, hb, hd, -⟩ := self_lb_maps y
  have h₃ : Real.sqrt 3 ≠ 0 := by positivity
  have hc := self_lb_cubic_rows S hs ht (c • J) (c • M - L) (c • M + L) hy
  rw [self_lb_rows S hs ht J _ _ hy,
    ← inv_mul_cancel_left₀ h₃ (selfModeInteraction (c • J) _ _ y _), hc, selfLBSource]
  simp only [← ha, ← hb, ← hd, selfLBCoeffA, selfLBCoeffB, selfLBCoeffD, map_sub, map_add,
    map_smul, smul_eq_mul, lb_three, _root_.mul_inv_rev]
  ring

end HarmonicMap
