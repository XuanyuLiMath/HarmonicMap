module

public import HarmonicMap.SixSphere.SelfWHOneSquare
public import HarmonicMap.SixSphere.SelfWHOnePotential
public import HarmonicMap.Defs.SelfWHForm
public import HarmonicMap.Defs.Harmonics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The derivative inequality in the even antipodal sector

III.4F.1 of `main.tex`. The cross term in (WH4) comes from the square of the
axial velocity minus the multiplier times the profile.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

private theorem wh_one_cross (X Y : 𝓗) (c L : ℝ) (hc : 0 ≤ c) :
    2 * (c * L) * ⟪Y, X⟫ ≤ c * ‖X‖ ^ 2 + c * L ^ 2 * ‖Y‖ ^ 2 := by
  have h := mul_nonneg hc (sq_nonneg ‖X - L • Y‖)
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_comm Y X] at h
  linarith only [h]

/-- Pointwise estimate for the derivative of the boundary term divided by the density. -/
theorem self_wh_one_diff (z : ℝ) (hz : z ≠ 0) (hs : 0 < 1 - z ^ 2) (X Y : 𝓗) :
    let s := 1 - z ^ 2
    let W := fun t => selfWHOneD t * selfWHOneL t
    (s * deriv W z - 6 * z * W z) * ‖Y‖ ^ 2 + 2 * W z * ⟪Y, X⟫ ≤
      selfWHOneForm z ‖X‖ ‖Y‖ - selfWHOnePhi s * ‖Y‖ ^ 2 := by
  intro s W
  have hc : 0 ≤ selfWHOneD z := by unfold selfWHOneD; positivity
  obtain ⟨ha, hb, -, -⟩ := self_wh_one_potential z hs
  have he : 5 * 0.7789 / s ≤ 5 * (selfWRSigma / s) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num [selfWRSigma]) hs.le
  have hp := self_wh_one_square z hz hs
  have h := wh_one_cross X Y (selfWHOneD z) (selfWHOneL z) hc
  unfold selfWHOneForm
  dsimp only
  unfold W s
  unfold s at he
  change selfWHOneD z ≤ _ at hb
  linarith only [h, mul_le_mul_of_nonneg_right hb (sq_nonneg ‖X‖),
    mul_le_mul_of_nonneg_right ha (sq_nonneg ‖Y‖),
    mul_le_mul_of_nonneg_right he (sq_nonneg ‖Y‖),
    mul_le_mul_of_nonneg_right hp (sq_nonneg ‖Y‖)]

end HarmonicMap
