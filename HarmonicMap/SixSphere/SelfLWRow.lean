module

public import HarmonicMap.SixSphere.SelfLWSquare
public import HarmonicMap.SixSphere.SelfLWProfile
public import HarmonicMap.SixSphere.SelfLWTransfer
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring

/-!
# The two radial identities for (6B.5)

III.6B.3 and III.6C.2–3 of `main.tex`. The mean uses the derivative of D.
The full norm includes the derivative of C as well.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two versions of the potential on the radius axis. -/
theorem self_lw_identity (i j k l m n d e B V t r : ℝ) (hs : r ^ 2 = 1 - t ^ 2) :
    let c := selfLWC i j k l m n B V r
    let u := selfLWD d e B V r
    let F := -(t * r) * selfLWDPrime d e B V r
    let C := -(t * r) * selfLWCPrime i j k l m n B V r
    let E := c - (1 - 7 * t ^ 2) * u - t * F
    E = selfLWJ i j k l m n d e B V r ∧
      c * E - t * u * C = selfLWPotential i j k l m n d e B V r := by
  dsimp only [selfLWPotential, selfLWJ]
  rw [hs]
  constructor <;> ring

/-- The constant mode after transferring the derivative to the multiplier. -/
theorem self_lw_mean (a : 𝔼) (ha : ‖a‖ = 1)
    (i j k l m n d e B V : ℝ) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let A := fun t => selfLWC i j k l m n B V (r t) * W t +
      t * selfLWD d e B V (r t) * D t
    (∫ t, A t ∂ν) = ∫ t, W t * selfLWJ i j k l m n d e B V (r t) ∂ν := by
  intro ν r A
  obtain ⟨hc, -, -⟩ := self_lw_c i j k l m n B V
  obtain ⟨hu, hF, du⟩ := self_lw_multiplier d e B V
  have h₁ (t : ℝ) (_ : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) (0 / (1 - t ^ 2)) t := by
    rw [zero_div]
    exact hasDerivAt_const _ _
  have h := self_lw_transfer a ha hw hD (continuousOn_const (c := 1))
    (continuousOn_const (c := 0)) hc hu hF hd h₁ du
  dsimp only at h
  simp only [mul_one, mul_zero, sub_zero] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [(self_angular_poles a ha).1] with t ht
  exact congrArg (W t * ·)
    (self_lw_identity i j k l m n d e B V t (r t) (Real.sq_sqrt ht.le)).1

/-- Integral of the full square, with the two terms in (6B.5) separated. -/
theorem self_lw_row (a : 𝔼) (ha : ‖a‖ = 1)
    (i j k l m n d e B V : ℝ) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let A := fun t => selfLWC i j k l m n B V (r t) * W t +
      t * selfLWD d e B V (r t) * D t
    (∫ t, A t ^ 2 ∂ν) =
      ∫ t, selfLWPotential i j k l m n d e B V (r t) * W t ^ 2 +
        t ^ 2 * selfLWD d e B V (r t) ^ 2 * D t ^ 2 ∂ν := by
  intro ν r A
  obtain ⟨hc, hC, dc⟩ := self_lw_c i j k l m n B V
  obtain ⟨hu, hF, du⟩ := self_lw_multiplier d e B V
  refine (self_lw_square a ha hw hD hc hC hu hF du hd dc).trans (integral_congr_ae ?_)
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have h := (self_lw_identity i j k l m n d e B V t (r t) (Real.sq_sqrt ht.le)).2
  dsimp only [r] at h ⊢
  rw [h]

end HarmonicMap
