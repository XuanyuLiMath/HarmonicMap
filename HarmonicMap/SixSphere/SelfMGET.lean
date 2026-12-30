module

public import HarmonicMap.SixSphere.SelfMGShift
public import HarmonicMap.SixSphere.SelfMGDiagonal
public import HarmonicMap.SixSphere.SelfMGExpand
import Mathlib.Tactic.Linarith

/-!
# The two-mode lower bound (ET2)

III.6B.4 of `main.tex`. Subtract the optimal multiple of the
third mode. The linear term sees only degrees three and five.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem mg_minimum {X Y E : ℝ}
    (h : ∀ q : ℝ, 0 ≤ E - 2 * q * (selfMGD * X - selfMGC * Y) + q ^ 2 * selfMGD) :
    selfMGD * (X - selfMGC / selfMGD * Y) ^ 2 ≤ E := by
  have hp := self_mg_positive
  have he : selfMGD * X - selfMGC * Y = selfMGD * (X - selfMGC / selfMGD * Y) := by
    rw [mul_sub, ← mul_assoc selfMGD (selfMGC / selfMGD), mul_div_cancel₀ selfMGC hp.ne']
  have hi := h (X - selfMGC / selfMGD * Y)
  rw [he] at hi
  linarith only [hi]

/-- The lower bound (ET2) on a single centered even component. -/
theorem self_mg_et (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, Real.sqrt (1 - t ^ 2) * W t ∂ν) = 0 →
      selfMGD * ((∫ t, selfMGThree t * W t ∂ν) -
        selfMGC / selfMGD * (∫ t, selfMGFive t * W t ∂ν)) ^ 2 ≤ selfMGEnergy ν W D := by
  intro ν h₀
  refine le_trans (mg_minimum ?_) (self_mg_gap a ha hw hD he hd h₀).2
  intro q
  obtain ⟨h₃, hT, -⟩ := self_mg_mode
  have h := self_mg_shift a ha hw hD he q hd h₀
  rw [self_mg_expand a ha hw hD h₃.continuousOn hT.continuousOn q,
    self_mg_row a ha hw hD hd h₀, self_mg_diagonal a ha] at h
  exact h

end HarmonicMap
