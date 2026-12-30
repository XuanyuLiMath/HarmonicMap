module

public import HarmonicMap.Defs.SelfNW
public import HarmonicMap.SixSphere.SelfNVOrthogonal
public import HarmonicMap.SixSphere.SelfNUFirst
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The diagonal and mixed skew products

III.7D.2 of `main.tex`. The two diagonal products
use the orthogonal projection factor 1/2. Each mixed term uses
the same bound as in the matrix remainder.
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

/-- The diagonal skew functional as a matrix of coefficients. -/
theorem self_nx_diag (S : 𝕄) (hs : Sᵀ = S) (x : 𝔽) :
    ‖selfNTRead selfNTUnitN (fun N => selfNTShift S N x x)‖ ≤ ‖S‖ * ‖x‖ ^ 2 / 2 := by
  refine self_nt_skew _ (by positivity) ?_ ?_
  · intro X Y r
    simp only [selfNTShift, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, real_inner_smul_left]
  · intro N hn
    exact (self_nv_pure S N hs hn x).trans_eq (by ring)

/-- Read off a quadratic upper bound from the absolute coefficients in a skew row. -/
theorem self_nx_price (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) (b v : 𝔽)
    {n : ℝ} {f : 𝓒} {a r s t A B C : ℝ}
    (hn : |n| ≤ a) (hf : selfNSAbs f r s t)
    (ha : r * 6.85 / 104 ≤ A) (hb : 0.708 * (a + 0.1203 * s) ≤ B)
    (hc : t * 6.85 / 104 ≤ C) :
    let p := 52 * ‖S‖ / 6.85
    ‖selfNTRead selfNTUnitN (selfNTSkew S b v n f)‖ ≤
      A * p * ‖b‖ ^ 2 + B * ‖b‖ * ‖v‖ + C * p * ‖v‖ ^ 2 := by
  intro p
  have h₀ := self_nu_scale n (self_nu_inner_n b v)
  have h₁ := self_nu_scale f.1 (self_nx_diag S hs b)
  have h₂ := self_nu_scale f.2.1 (self_nu_shift_n S hs ht hp b v)
  have h₃ := self_nu_scale f.2.2.1 (self_nu_shift_n S hs ht hp v b)
  have h₄ := self_nu_scale f.2.2.2 (self_nx_diag S hs v)
  refine (self_nu_add h₀ (self_nu_add (self_nu_add (self_nu_add h₁ h₂) h₃) h₄)).trans ?_
  have hX := mul_le_mul_of_nonneg_right hf.1 (show 0 ≤ ‖S‖ * ‖b‖ ^ 2 by positivity)
  have hV := mul_le_mul_of_nonneg_right hf.2.2 (show 0 ≤ ‖S‖ * ‖v‖ ^ 2 by positivity)
  have hY := mul_nonneg (norm_nonneg b) (norm_nonneg v)
  rw [show p = 1040 / 137 * ‖S‖ by unfold p; ring]
  linarith only [hX, hV, mul_le_mul_of_nonneg_right hf.2.1 hY, mul_le_mul_of_nonneg_right hn hY,
    mul_le_mul_of_nonneg_right ha (show 0 ≤ ‖S‖ * ‖b‖ ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hb hY,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ ‖S‖ * ‖v‖ ^ 2 by positivity)]

end HarmonicMap
