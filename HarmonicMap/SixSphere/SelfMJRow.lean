module

public import HarmonicMap.SixSphere.SelfMJEntry
public import HarmonicMap.SixSphere.SelfMJPrice
import Mathlib.Tactic.Linarith

/-!
# Lowering the derivative and potential coefficients

III.6B.4 and III.7C.1 of `main.tex`. Use the nonnegative energy
only for the derivative coefficient. All mass charges remain explicit.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The three inverse terms can be subtracted while retaining a constant row. -/
theorem self_mj_row (a : 𝔼) (ha : ‖a‖ = 1) {W D V P Q S : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (hv : ContinuousOn V (Icc (-1) 1)) (hp : Continuous P) (hq : Continuous Q) (hs : Continuous S)
    (i j k c m d η : ℝ)
    (hb : ∀ t : ℝ, 0 ≤ 1 - t ^ 2 →
      m ≤ V t - i * P (t ^ 2) - j * Q (t ^ 2) - k * S (t ^ 2) - c)
    (hη : η ≤ 1 - d) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    0 ≤ selfMGEnergy ρ W D →
      selfMJRow ρ η m W D +
        (d * selfMGEnergy ρ W D + i * selfMJMass ρ P W + j * selfMJMass ρ Q W +
          k * selfMJMass ρ S W + c * (∫ t, W t ^ 2 ∂ρ)) ≤
      ∫ t, selfMJEntry t (W t) (D t) (V t) ∂ρ := by
  intro ρ hE
  have h := self_mj_price a ha hw hv hp hq hs i j k c m hb
  rw [self_mj_entry a ha hw hd hv]
  unfold selfMJRow
  unfold ρ at *
  linarith only [h, mul_le_mul_of_nonneg_right hη hE]

end HarmonicMap
