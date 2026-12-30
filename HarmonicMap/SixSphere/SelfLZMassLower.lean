module

public import HarmonicMap.SixSphere.SelfLZMass
public import HarmonicMap.SixSphere.SelfLZBound
public import HarmonicMap.SixSphere.SelfLZLinear
public import HarmonicMap.SixSphere.SelfLYDerivative
public import HarmonicMap.SixSphere.SelfLYLower
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Full norm in row 2 of (EV7)

III.6B.3 and III.6C.2–3 of `main.tex`. Combine the two directions
using their dual weights, then apply (6B.5).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two full norm tests of (6B.5) applied to row 2. -/
theorem self_lz_mass_lower (a : 𝔼) (ha : ‖a‖ = 1)
    {W D : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t)
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, Real.sqrt (1 - t ^ 2) * W t ∂ν) = 0 →
    1 / 144 * selfLZMass ν (selfLZEntry 1 1 12 0 7 1 14 (-2) W D) ≤
      selfLZBound ν selfLYLower 0.49 W D := by
  intro ν h₀
  have hp0 := (self_lz_price 1 1 12 0 7 1 14 (-2)).div_const 20
  have hz0 : Continuous (fun r => (14 + (-2) * selfLWNu r) ^ 2) := by
    unfold selfLWNu
    fun_prop
  have hq : Continuous selfLYLower := by unfold selfLYLower; fun_prop
  rw [self_lz_mass a ha hw hD hd, self_lz_scale]
  refine self_lz_bound a ha hw hD hd he (by norm_num)
    (hp0.const_mul _) (hz0.const_mul _) hq ?_ ?_ h₀
  · intro r hr hr'
    exact (self_ly_derivative hr hr').2.1
  · intro r hr hr'
    linarith only [self_ly_lower hr hr']

end HarmonicMap
