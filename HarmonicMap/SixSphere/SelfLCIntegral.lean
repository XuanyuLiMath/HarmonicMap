module

public import HarmonicMap.SixSphere.SelfLCPoint
public import HarmonicMap.SixSphere.SelfLCShift
public import HarmonicMap.SixSphere.SelfLCCollect
public import HarmonicMap.SixSphere.SelfPairDerivative
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp

/-!
# The fixed source of the quadratic mode

III.6A.1 and III.6A.5 of `main.tex`. Integrate (EV9) at the
two actual lowering coordinates. The high average is retained
in a separate signed integral.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lc_pure {y : ℝ → 𝓑} (hy : ContinuousOn y (Icc (-1) 1)) :
    ContinuousOn (fun t => ‖selfLBLower (y t)‖ ^ 2) (Icc (-1) 1) := by
  have h : ContinuousOn (fun t => ∑ k, degreeStep 5 1 k (y t k)) (Icc (-1) 1) :=
    continuousOn_finsetSum _ fun k _ =>
      (degreeStep 5 1 k).continuous.comp_continuousOn (continuousOn_pi.mp hy k)
  exact (h.const_smul (selfModeV 2)⁻¹).norm.pow 2

private theorem lc_high {y : ℝ → 𝓑} {F : ℝ → 𝔽} (S : 𝕄)
    (hy : ContinuousOn y (Icc (-1) 1)) (hF : ContinuousOn F (Icc (-1) 1)) :
    ContinuousOn (fun t => selfLCHigh S (F t) t (y t)) (Icc (-1) 1) := by
  have h : ContinuousOn (fun t : ℝ => 216 * Real.sqrt (1 - t ^ 2)) (Icc (-1) 1) := by
    fun_prop
  exact h.mul (self_pair_continuous hF (continuousOn_const (c := selfLBField S)) hy)

/-- The integrated form of (EV9) including both shifts and the signed high mean. -/
theorem self_lc_integral (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    (h₀ : ℝ) (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    {F Y D : ℝ → 𝔽} (B : ℝ → 𝔽 → 𝔽) (z : ℝ → 𝓑)
    (hF : ContinuousOn F (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun t k => harmonicProj 5 2 (fun η : 𝕋 => B t η k)
    let P := selfLCMean b v
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let U := fun t => Y t + (1 / Real.sqrt 5) • P t
    let T := fun t => D t + (45 * Real.sqrt 5 / 66 * (t * (1 - 0.8 * t ^ 2))) • b
    let W := fun t => 2 * r t *
      (∫ η : 𝕋, selfAKTheta ((54 : ℝ) • S) η * ⟪F t, degreePart 5 2 (B t) η⟫ ∂σ)
    let A := fun t => selfLBFixed b v h₀ S t (y t)
    let G := fun t => selfLCPure (y t) (z t)
    let L := fun t => selfLCLow b v h₀ S t (y t)
    let H := fun t => selfLCHigh S (F t - P t) t (y t)
    ContinuousOn y (Icc (-1) 1) → ContinuousOn z (Icc (-1) 1) →
    (∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • z t) t) →
    (∀ t ∈ Icc (-1 : ℝ) 1,
      selfLBLower (y t) = Real.sqrt 6 • selfLALinear (Y t) ∧
      selfLBLower (z t) = Real.sqrt 6 • selfLALinear (D t)) →
    Integrable A ν → Integrable G ν ∧ Integrable L ν ∧ Integrable H ν ∧
      14 * (∫ t, ‖U t‖ ^ 2 ∂ν) + 5.5 * (∫ t, ‖T t‖ ^ 2 ∂ν) + (∫ t, A t ∂ν) +
        (∫ t, W t ∂ν) = (∫ t, G t ∂ν) + (∫ t, selfLCCost b v t ∂ν) +
          (∫ t, L t ∂ν) + (∫ t, H t ∂ν) := by
  intro ν y P r U T W A G L H hy hz hd he iA
  have cP : ContinuousOn P (Icc (-1) 1) := by
    unfold P selfLCMean
    fun_prop
  have iU : Integrable (fun t => ‖U t‖ ^ 2) ν :=
    self_pair_integrable a ha ((hY.add (cP.const_smul (1 / Real.sqrt 5))).norm.pow 2)
  have iT : Integrable (fun t => ‖T t‖ ^ 2) ν := by
    apply self_pair_integrable a ha
    unfold T
    fun_prop
  have iW : Integrable W ν := by
    refine (self_pair_integrable a ha (lc_high S hy hF)).congr ?_
    filter_upwards with t
    exact (self_lc_cross S (r t) (F t) (B t)).symm
  have iG : Integrable G ν := self_pair_integrable a ha
    ((continuousOn_const.mul (lc_pure hy)).add (continuousOn_const.mul (lc_pure hz)))
  have iH : Integrable H ν := self_pair_integrable a ha (lc_high S hy (hF.sub cP))
  obtain ⟨iD, eD⟩ := self_lc_shift a ha b hy hz hd
  refine self_lc_collect (k := 15 * Real.sqrt 5 / 2) (L := L)
    iU iT iA iW iG (self_lc_cost a ha b v).1 iH iD eD ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht'
  obtain ⟨h₁, h₂⟩ := he t (abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht').le))
  exact self_lc_point b v h₀ S hs ht t (F t) (Y t) (D t) (B t) (z t) h₁ h₂

end HarmonicMap
