module

public import HarmonicMap.Defs.SelfOE
public import HarmonicMap.SixSphere.SelfOBTest
public import HarmonicMap.SixSphere.SelfNEFrame
import Mathlib.Tactic.Ring

/-!
# The cost on the diagonal axes

III.7D.3 of `main.tex`. Read the mixed term on the
shifted diagonal and use ordinary squared coordinates for
the two terms in the projection bound.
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

/-- The part of the first square left after the cost of the shifted cubic matrix. -/
theorem self_oe_expand (b v x y : 𝔽) (D : 𝕄) (hs : Dᵀ = D) (hz : D.trace = 0)
    (hd : ∀ i j, i ≠ j → D i j = 0) (ρ : ℝ) :
    ρ * (‖x‖ ^ 2 + ‖y‖ ^ 2 / 14) + 2 * (selfOEProduct b v x y * Dᵀ).trace =
      ∑ i, (ρ * (x i ^ 2 + y i ^ 2 / 14) + 2 * D i i * (b i * x i + v i * y i)) := by
  have hi (x y : 𝔽) : (∑ i, x i * y i) = ⟪x, y⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
  have he (z : 𝔽) : (∑ i, z i ^ 2) = ‖z‖ ^ 2 := by
    simpa only [sq, real_inner_self_eq_norm_sq] using hi z z
  have hm := (self_ne_frame D hz hd).1
  unfold selfOEProduct
  rw [self_ob_test b v x y D hs hz, ← hi, ← hi, ← he, ← he]
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm, hm]
  ring

end HarmonicMap
