module

public import HarmonicMap.Defs.SelfWRFour
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The weak rotation in the displacement remainder

III.4B.4 and III.4C.2, `main.tex` lines 14309–14346 and 14687–14707.
The weak part of the displacement contributes the constant shift
from B to C. Reflection in signed height then reduces the difference
of angular variances to a single integral.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Separate the strong displacement and express the shifted weak rotation by the variance. -/
theorem self_delta_rotation (a : 𝔼) (ha : ‖a‖ = 1) {V Δ : ℝ → ℝ}
    (hV : ContinuousOn V (Icc (-1) 1)) (hΔ : ContinuousOn Δ (Icc (-1) 1)) (b v : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let U := fun z => (V z - V (-z)) / 4
    let S := fun z => Δ z - U z
    let m := b + 95 * (v - 0.2 * b)
    let B := fun z : ℝ => selfWRFourB b (10 * v) (z ^ 2)
    let C := fun z : ℝ => selfWRFourC b (10 * v) (z ^ 2)
    (∫ z, z * m * Δ z ∂ν) + (∫ z, z * B z * U z ∂ν) =
      (∫ z, z * m * S z ∂ν) + (∫ z, z * C z * U z ∂ν) ∧
    (∫ z, z * C z * U z ∂ν) = 1 / 2 * (∫ z, z * C z * V z ∂ν) := by
  intro ν U S m B C
  have hr : ContinuousOn (fun z => V (-z)) (Icc (-1) 1) :=
    hV.comp continuousOn_id.neg fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have hu : ContinuousOn U (Icc (-1) 1) := (hV.sub hr).div_const 4
  have hs : ContinuousOn S (Icc (-1) 1) := hΔ.sub hu
  have hb : ContinuousOn B (Icc (-1) 1) := by unfold B selfWRFourB; fun_prop
  have he (z : ℝ) : C z = B z + m := by
    unfold C selfWRFourC B selfWRFourMoment m
    ring
  have hc : ContinuousOn C (Icc (-1) 1) := by
    rw [funext he]
    exact hb.add continuousOn_const
  have hi {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1)) :
      Integrable (fun z => z * f z * g z) ν :=
    self_pair_integrable a ha ((continuousOn_id.mul hf).mul hg)
  constructor
  · rw [← integral_add (hi (continuousOn_const (c := m)) hΔ) (hi hb hu),
      ← integral_add (hi (continuousOn_const (c := m)) hs) (hi hc hu)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [S]
    rw [he]
    ring
  · let T := fun z => z * C z * V z
    have hν : MeasurePreserving (fun z : ℝ => -z) ν ν := self_angular_reflect a
    have it : Integrable T ν := hi hc hV
    have ir : Integrable (fun z => T (-z)) ν := hν.integrable_comp_of_integrable it
    have ht : (∫ z, T (-z) ∂ν) = ∫ z, T z ∂ν :=
      hν.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding T
    calc
      _ = ∫ z, (T z + T (-z)) / 4 ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only [U, T, C]
        rw [neg_sq]
        ring
      _ = _ := by
        rw [integral_div, integral_add it ir, ht]
        unfold T
        ring

end HarmonicMap
