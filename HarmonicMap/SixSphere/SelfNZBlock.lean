module

public import HarmonicMap.SixSphere.SelfNUFirst
public import HarmonicMap.SixSphere.SelfNZUpper
public import HarmonicMap.SixSphere.SelfLIOperator
public import HarmonicMap.Defs.SelfNW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The product terms of the fifth symmetric mode

III.7D.2 of `main.tex`. Keep the factor p in
each shifted product until after the mixed coefficient is bounded.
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

/-- The angular factor on the shifted terms with its dependence on p. -/
theorem self_nz_shift (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (x y : 𝔽) :
    ‖selfNTRead selfNTUnitR (fun T => selfNTShift S T x y)‖ ≤
      0.913 * 0.1203 * (52 * ‖S‖ / 6.85) * ‖x‖ * ‖y‖ := by
  apply (self_nu_direct_r x (toEuclideanLin S y)).trans
  exact (mul_le_mul_of_nonneg_left (self_li_operator S hs ht y)
    (show 0 ≤ 0.913 * ‖x‖ by positivity)).trans_eq (by ring)

/-- The three direct terms at degree five. -/
theorem self_nz_low (b v : 𝔽) {a : 𝓡}
    (ha : selfNFWithin a 19.1 23.8 4.2 11.3 0.4 2.5) :
    ‖selfNTRead selfNTUnitR (selfNTLow b v a)‖ ≤
      0.913 * selfNUQuad 23.8 11.3 2.5 ‖b‖ ‖v‖ := by
  have h₁ := self_nu_scale a.1 (self_nu_inner_r b b)
  have h₂ := self_nu_scale a.2.1 (self_nu_inner_r b v)
  have h₃ := self_nu_scale a.2.2 (self_nu_inner_r v v)
  have hx : |a.1| ≤ 23.8 := abs_le.mpr ⟨by linarith only [ha.1.1], ha.1.2⟩
  have hy : |a.2.1| ≤ 11.3 := abs_le.mpr ⟨by linarith only [ha.2.1.1], ha.2.1.2⟩
  have hz : |a.2.2| ≤ 2.5 := abs_le.mpr ⟨by linarith only [ha.2.2.1], ha.2.2.2⟩
  refine (self_nu_add (self_nu_add h₁ h₂) h₃).trans ?_
  unfold selfNUQuad
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg ‖b‖),
    mul_le_mul_of_nonneg_right hy (mul_nonneg (norm_nonneg b) (norm_nonneg v)),
    mul_le_mul_of_nonneg_right hz (sq_nonneg ‖v‖)]

/-- All terms outside the fixed-matrix multiple at degree five. -/
theorem self_nz_block (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (hp : 52 * ‖S‖ / 6.85 ≤ 1)
    (b v : 𝔽) {a : 𝓡} {f : 𝓒}
    (ha : selfNFWithin a 19.1 23.8 4.2 11.3 0.4 2.5)
    (hf : selfNRWithin f (-17.4) (-1.5) 1 26.6 (-16.5) 1.1 4.9 24.2) :
    let p := 52 * ‖S‖ / 6.85
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    ‖selfNTRead selfNTUnitR (fun T =>
      selfNTLow b v a T + selfNTBlock b v (selfNTShift S) f T)‖ ≤ (1.094 + 0.102 * p) * g := by
  intro p g
  have h : selfNSAbs f 17.4 43.1 24.2 := by
    refine ⟨abs_le.mpr ⟨hf.1.1, by linarith only [hf.1.2]⟩, ?_,
      abs_le.mpr ⟨by linarith only [hf.2.2.2.1], hf.2.2.2.2⟩⟩
    have h₁ : |f.2.1| ≤ 26.6 := abs_le.mpr ⟨by linarith only [hf.2.1.1], hf.2.1.2⟩
    have h₂ : |f.2.2.1| ≤ 16.5 := abs_le.mpr ⟨hf.2.2.1.1, by linarith only [hf.2.2.1.2]⟩
    linarith only [h₁, h₂]
  have h₀ := self_nu_block b v (by positivity) (self_nz_shift S hs ht) h
  exact (self_nu_add (self_nz_low b v ha) h₀).trans
    (self_nz_upper (by positivity) hp (norm_nonneg _) (norm_nonneg _))

end HarmonicMap
