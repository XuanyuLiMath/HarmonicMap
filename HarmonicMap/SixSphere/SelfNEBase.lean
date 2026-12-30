module

public import HarmonicMap.SixSphere.SelfNEExact
public import HarmonicMap.SixSphere.SelfNEScalar
public import HarmonicMap.SixSphere.SelfNERound
public import HarmonicMap.SixSphere.SelfLIOperator
import Mathlib.Tactic.Linarith

/-!
# Fixed part before the inverse

III.7B.3 of `main.tex`. Use the trace-free operator bound for all
three contractions.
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


/-- The two lower bounds preceding (7B.3), retaining the full joint square. -/
theorem self_ne_base (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) {h : ℝ} (hh : 0 ≤ h)
    (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let X := ‖b‖
    let V := ‖v‖
    let Y := ⟪b, v⟫
    let B := ⟪b, toEuclideanLin S b⟫
    let Z := ⟪b, toEuclideanLin S v⟫
    let W := ⟪v, toEuclideanLin S v⟫
    1.666 * X ^ 2 + 2.8 * V ^ 2 - (1.12 + 132.45 * h) * Y +
      (-2.615 * p * X ^ 2 + 3.976 * p * Y - 0.012 * p * X * V - 7.46 * p * V ^ 2 +
        selfNEReserve p X V Y B Z W) ≤
      (∫ t, selfLAZeroLow b v (selfLCMean b v t) t h S ∂ν) +
        (∫ t, selfLCCost b v t ∂ν) := by
  intro ν p X V Y B Z W
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hx : 0 ≤ X := norm_nonneg _
  have hv : 0 ≤ V := norm_nonneg _
  have hy : |Y| ≤ X * V := abs_real_inner_le_norm _ _
  have aux (u z : 𝔽) :
      |⟪u, toEuclideanLin S z⟫| ≤ 0.1203 * p * ‖u‖ * ‖z‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_right_comm (0.1203 * p), mul_comm _ ‖u‖]
    exact mul_le_mul_of_nonneg_left (self_li_operator S hs ht z) (norm_nonneg _)
  have hb : |B| ≤ 0.1203 * p * X ^ 2 := by rw [sq, ← mul_assoc]; exact aux b b
  have hw : |W| ≤ 0.1203 * p * V ^ 2 := by rw [sq, ← mul_assoc]; exact aux v v
  have hc := self_ne_round p X V Y B Z W hp hx hv hy hb (aux b v) hw
  rw [self_ne_exact a ha b v h S hs]
  refine (add_le_add (self_ne_scalar X V Y h hh hy) hc).trans_eq ?_
  exact add_right_comm _ _ _

end HarmonicMap
