module

public import HarmonicMap.SixSphere.SelfLZMass
public import HarmonicMap.SixSphere.SelfLZBound
public import HarmonicMap.SixSphere.SelfLZLinear
public import HarmonicMap.SixSphere.SelfLYDerivative
public import HarmonicMap.SixSphere.SelfLYSkew
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Full norm in row 4 of (EV7)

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

/-- The two full norm tests of (6B.5) applied to row 4. -/
theorem self_lz_mass_skew (a : 𝔼) (ha : ‖a‖ = 1)
    {W D : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t)
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, Real.sqrt (1 - t ^ 2) * W t ∂ν) = 0 →
    1 / 60 * selfLZMass ν (selfLZEntry 1 0 4 0 5 0 10 0 W D) +
      0.30 * selfLZMass ν (selfLZEntry 1 0 (-1) 0 0 0 0 0 W D) ≤
      selfLZBound ν selfLYSkew 0.60 W D := by
  intro ν h₀
  have hp0 := (self_lz_price 1 0 4 0 5 0 10 0).div_const 20
  have hz0 : Continuous (fun r => (10 + 0 * selfLWNu r) ^ 2) := by
    unfold selfLWNu
    fun_prop
  have hp1 := (self_lz_price 1 0 (-1) 0 0 0 0 0).div_const 20
  have hz1 : Continuous (fun r => (0 + 0 * selfLWNu r) ^ 2) := by
    unfold selfLWNu
    fun_prop
  have hq : Continuous selfLYSkew := by unfold selfLYSkew; fun_prop
  rw [self_lz_mass a ha hw hD hd, self_lz_mass a ha hw hD hd,
    self_lz_linear a ha hw hD _ _ hp0 hz0 hp1 hz1]
  refine self_lz_bound a ha hw hD hd he (by norm_num)
    ((hp0.const_mul _).add (hp1.const_mul _))
    ((hz0.const_mul _).add (hz1.const_mul _)) hq ?_ ?_ h₀
  · intro r hr hr'
    exact (self_ly_derivative hr hr').2.2.2
  · intro r hr hr'
    linarith only [self_ly_skew hr hr']

end HarmonicMap
