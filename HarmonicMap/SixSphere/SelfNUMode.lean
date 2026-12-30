module

public import HarmonicMap.SixSphere.SelfNUFirst
public import HarmonicMap.SixSphere.SelfNUFold
public import HarmonicMap.SixSphere.SelfNUSeven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Frobenius estimates at degree seven

III.7B.8 of `main.tex`. Use the signed direct
coefficients after addition of (7B.5). The other ordered
terms have separate absolute bounds.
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

private theorem nu_low (b v : 𝔽) {x : 𝓡}
    (hx : selfNFWithin x (-5.5) 5.5 (-4.65) 4.65 (-0.82) 0.82) :
    ‖selfNTRead selfNTUnitR (selfNTLow b v x)‖ ≤ 0.913 * selfNUQuad 5.5 4.65 0.82 ‖b‖ ‖v‖ := by
  have h₁ := self_nu_scale x.1 (self_nu_inner_r b b)
  have h₂ := self_nu_scale x.2.1 (self_nu_inner_r b v)
  have h₃ := self_nu_scale x.2.2 (self_nu_inner_r v v)
  refine (self_nu_add (self_nu_add h₁ h₂) h₃).trans ?_
  unfold selfNUQuad
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mpr hx.1) (sq_nonneg ‖b‖),
    mul_le_mul_of_nonneg_right (abs_le.mpr hx.2.1) (mul_nonneg (norm_nonneg b) (norm_nonneg v)),
    mul_le_mul_of_nonneg_right (abs_le.mpr hx.2.2) (sq_nonneg ‖v‖)]

private theorem nu_mixed (b v : 𝔽) {y : ℝ} (hy : y ∈ Icc (-3.1) 3.1) :
    ‖selfNTRead selfNTUnitN (fun N => y * ⟪b, toEuclideanLin N v⟫)‖ ≤
      0.708 * selfNUQuad 0 3.1 0 ‖b‖ ‖v‖ := by
  refine (self_nu_scale y (self_nu_inner_n b v)).trans ?_
  unfold selfNUQuad
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mpr hy)
    (mul_nonneg (norm_nonneg b) (norm_nonneg v))]

/-- The two totals at degree seven in III.7B.8. -/
theorem self_nu_mode (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) (b v : 𝔽) {x : 𝓡} {y : ℝ} {R U A B L V D : 𝓒}
    (hx : selfNFWithin (selfNRA x R) (-5.5) 5.5 (-4.65) 4.65 (-0.82) 0.82)
    (hy : selfNRSkew y L ∈ Icc (-3.1) 3.1)
    (hu : selfNSAbs U 1.96 8.50 5.15) (ha : selfNSAbs A 17.4 6.4 3.8)
    (hb : selfNSAbs B 49 74 23) (hv : selfNSAbs V 2.94 13.2 7.6)
    (hd : selfNSAbs D 25 25 5.3) :
    ‖selfNTRead selfNTUnitR (selfNTR S b v x R U A B)‖ ≤ selfNUQuad 6 5.9 1.6 ‖b‖ ‖v‖ ∧
    ‖selfNTRead selfNTUnitN (selfNTN S b v y L V D)‖ ≤ selfNUQuad 0.6 3.7 0.75 ‖b‖ ‖v‖ := by
  have h₁ := self_nu_block b v (by positivity) (self_nu_shift_r S hs ht hp) hu
  have h₂ := self_nu_block b v (by positivity) (self_nu_raise S hs ht hp) ha
  have h₃ := self_nu_block b v (by positivity) (self_nu_tangent S hs ht hp) hb
  have h₄ := self_nu_block b v (by positivity) (self_nu_shift_n S hs ht hp) hv
  have h₅ := self_nu_block b v (by positivity) (self_nu_d S hs ht hp) hd
  obtain ⟨er, en⟩ := self_nu_seven ‖b‖ ‖v‖ (norm_nonneg _) (norm_nonneg _)
  constructor
  · have h := self_nu_add (self_nu_add (self_nu_add (nu_low b v hx) h₁) h₂) h₃
    refine le_trans (le_of_eq (congrArg (fun M : 𝕄 => ‖M‖) ?_)) (h.trans er)
    ext i j
    exact self_nu_fold_r S b v x R U A B _ (self_nt_shape i j).1
  · have h := self_nu_add (self_nu_sub (nu_mixed b v hy) h₄) h₅
    refine le_trans (le_of_eq (congrArg (fun M : 𝕄 => ‖M‖) ?_)) (h.trans en)
    ext i j
    exact self_nu_fold_n S b v y L V D _ (self_nt_shape i j).2.2

end HarmonicMap
