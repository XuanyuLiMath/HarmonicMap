module

public import HarmonicMap.SixSphere.SelfLGDerivative
public import HarmonicMap.SixSphere.SelfLFSquare
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring

/-!
# One scalar entry of a weighted column

III.6B.1 and III.6C.1 of `main.tex`. The weighted derivative of the
coefficient is −zr times the radius derivative. The divergence
correction from (6A.2) combines with it to give (6C.1).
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

/-- The vector of radial coefficients, viewed as a polynomial in the radius. -/
theorem self_lg_coefficient (i j k B V t : ℝ) {r : ℝ} (hr : r = Real.sqrt (1 - t ^ 2))
    (hs : r ^ 2 = 1 - t ^ 2) :
    selfLGC i j k B V r =
      i * selfLFU B V t + j * selfLFM B V t + k * selfLFG B V t := by
  dsimp only [selfLGC, selfLFU, selfLFM, selfLFG]
  rw [hs, hr]
  ring

private theorem lg_potential (i j k d B V t : ℝ) {r : ℝ} (hs : r ^ 2 = 1 - t ^ 2) :
    let C := selfLGC i j k B V r
    let D := d * (13 * B + 16 * V) + 6 * d * B * t ^ 2
    let E := C - (1 - 7 * t ^ 2) * D - 2 * t ^ 2 * (1 - t ^ 2) * (6 * d * B)
    C * E - t * D * (-(t * r) * selfLGPrime i j k B V r) =
      selfLGPotential i j k d B V r := by
  intro C D E
  dsimp only [selfLGPotential]
  rw [hs]
  unfold E D C
  ring

/-- The column norm identity for (EV1), before summing the two directions. -/
theorem self_lg_square (a : 𝔼) (ha : ‖a‖ = 1) (i j k d B V : ℝ) {W D : ℝ → ℝ}
    (hW : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let C := fun t => i * selfLFU B V t + j * selfLFM B V t + k * selfLFG B V t
    let A := fun t => C t * W t + t * (d * selfLFD B V t) * D t
    (∫ t, A t ^ 2 ∂ν) =
      ∫ t, selfLGPotential i j k d B V (r t) * W t ^ 2 +
        t ^ 2 * (d * selfLFD B V t) ^ 2 * D t ^ 2 ∂ν := by
  intro ν r C A
  obtain ⟨hc, hC, hdc⟩ := self_lg_derivative i j k B V
  have e (t : ℝ) : d * (13 * B + 16 * V) + 6 * d * B * t ^ 2 = d * selfLFD B V t := by
    unfold selfLFD
    ring
  refine Eq.trans ?_ ((self_lf_square a ha (d * (13 * B + 16 * V)) (6 * d * B)
    hW hD hc hC hd hdc).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have ht' : (r t) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht.le
    dsimp only [A, C]
    rw [self_lg_coefficient i j k B V t rfl ht', e]
  · refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have ht' : (r t) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht.le
    have hf := lg_potential i j k d B V t ht'
    dsimp only at hf ⊢
    rw [hf, e]

end HarmonicMap
