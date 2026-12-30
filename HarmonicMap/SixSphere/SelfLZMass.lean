module

public import HarmonicMap.SixSphere.SelfLZContinuous
public import HarmonicMap.SixSphere.SelfLWRow
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Full norm for two input directions

III.6B.3 and III.6C.2–3 of `main.tex`. The direction weights 20
and 280 account for the 1/14 in (6C.1).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The squared column norm after integration by parts in both input directions. -/
theorem self_lz_mass (a : 𝔼) (ha : ‖a‖ = 1)
    {W D : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) (i j k l m n d e : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfLZMass ν (selfLZEntry i j k l m n d e W D) =
      selfLZForm ν (fun r => selfLWPrice i j k l m n d e r / 20)
        (fun r => (d + e * selfLWNu r) ^ 2) W D := by
  intro ν
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let X := fun B V t => selfLWPotential i j k l m n d e B V (r t) * W t ^ 2 +
    t ^ 2 * selfLWD d e B V (r t) ^ 2 * D t ^ 2
  have hi (B V : ℝ) : Integrable (X B V) ν := by
    obtain ⟨hc, hu, -⟩ := self_lz_continuous i j k l m n d e B V
    apply self_pair_integrable a ha
    unfold X r
    fun_prop
  have hx (B V : ℝ) : (∫ t, selfLZEntry i j k l m n d e W D B V t ^ 2 ∂ν) =
      ∫ t, X B V t ∂ν := self_lw_row a ha i j k l m n d e B V hw hD hd
  unfold selfLZMass selfLZForm
  rw [hx, hx, ← integral_div, ← integral_div,
    ← integral_add ((hi 1 0).div_const 20) ((hi 0 1).div_const 280)]
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht
  dsimp only [X, selfLWPrice, selfLWD, selfLZK, r]
  rw [Real.sq_sqrt ht.le]
  ring

end HarmonicMap
