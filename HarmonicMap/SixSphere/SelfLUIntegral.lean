module

public import HarmonicMap.SixSphere.SelfLUApply
public import HarmonicMap.SixSphere.SelfLUPoint
public import HarmonicMap.SixSphere.SelfLUCost
public import HarmonicMap.SixSphere.SelfLUContinuous

/-!
# The full radial norm in (EV7)

III.6B.3 of `main.tex`. Apply the six angular bounds
pointwise before integrating.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Bound the full part of the cost with the larger inverse weight on the skew field. -/
theorem self_lu_integral (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) {X Y : ℝ → 𝓧}
    (hx : ContinuousOn X (Icc (-1) 1)) (hy : ContinuousOn Y (Icc (-1) 1))
    (hX : ∀ t, selfLUShape (X t)) (hY : ∀ t, selfLUShape (Y t)) {w : ℝ} (hw : 1 < w)
    {y z : ℝ} (hy₀ : 0 ≤ y) (hyz : y ≤ z) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let f := fun t => selfLUAct b (X t) + selfLUAct v (Y t)
    (∫ t, selfLUCost y z (f t) ∂ν) ≤
      (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) * ∫ t, selfLUPair w y z z (X t) (Y t) ∂ν := by
  intro ν f
  have hf := (self_lu_apply a ha b v hx hy).1
  have hi := (self_lu_cost a ha hf y z).1
  have hj := self_pair_integrable a ha (self_lu_pair_continuous w y z z hx hy)
  rw [← integral_const_mul]
  exact integral_mono hi (hj.const_mul _) fun t =>
    self_lu_point b v hw hy₀ (hy₀.trans hyz) hyz le_rfl (hX t) (hY t)

end HarmonicMap
