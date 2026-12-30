module

public import HarmonicMap.SixSphere.SelfLUIntegral
public import HarmonicMap.SixSphere.SelfLUShape
public import HarmonicMap.SixSphere.SelfLUVariable
public import HarmonicMap.SixSphere.SelfLUWeights

/-!
# Two applications of the angular estimate

III.6B.3 of `main.tex`. The radial average has its
own coefficient on each column. On the skew terms
use the larger correction.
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

/-- First step of (EV7), before the one-dimensional estimates in (6B.5). -/
theorem self_lu_bound (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) {X Y : ℝ → 𝓧}
    (hx : ContinuousOn X (Icc (-1) 1)) (hy : ContinuousOn Y (Icc (-1) 1))
    (hX : ∀ t, selfLUShape (X t)) (hY : ∀ t, selfLUShape (Y t)) {w : ℝ} (hw : 1 < w)
    {p g m : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hg : 0 ≤ g)
    (hg' : g < 5 / 3) (hm : m < 0.243) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let f := fun t => selfLUAct b (X t) + selfLUAct v (Y t)
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    let y := (selfLQY p g δ c)⁻¹
    let z := (selfLQZ p g δ c)⁻¹
    selfLTVariable ν p g δ c f ≤
      (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) *
        ((∫ t, selfLUPair w y z z (X t) (Y t) ∂ν) +
          selfLUPair w (selfLQMuY p g δ c) (selfLQMuZ p g δ c) (selfLQMuN p g δ c)
            (∫ t, X t ∂ν) (∫ t, Y t ∂ν)) := by
  intro ν f δ c y z
  obtain ⟨hZ, hZY, hμ, hμ', hN, hN'⟩ := self_lu_weights hp hp' hg hg' hm
  have h₀ : 0 ≤ y := inv_nonneg.mpr (hZ.le.trans hZY)
  have h₁ : y ≤ z := by simpa only [one_div] using one_div_le_one_div_of_le hZ hZY
  obtain ⟨hf, hi⟩ := self_lu_apply a ha b v hx hy
  rw [self_lu_variable a ha hf, hi, mul_add]
  exact add_le_add (self_lu_integral a ha b v hx hy hX hY hw h₀ h₁)
    (self_lu_point b v hw hμ hμ' hN hN' (self_lu_shape a ha hx hX) (self_lu_shape a ha hy hY))

end HarmonicMap
