module

public import HarmonicMap.SixSphere.SelfZonalFirst
public import HarmonicMap.SixSphere.SelfZonalLow
public import HarmonicMap.SixSphere.SelfZonalTail
public import HarmonicMap.SixSphere.SelfZonalParity
public import HarmonicMap.SixSphere.SelfEvenProjection
import Mathlib.Tactic.Ring

/-!
# The even and odd derivative remainders

III.2D.3, `main.tex` lines 11708–11728, (ER). The even mass tail
starts at four and the even energy tail at six. Orthogonality to
height lets the odd energy tail start at five.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem potential (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (k : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    (∫ t, (8 - 10 * s t) * f t ^ 2 ∂ν) + k * (∫ t, s t * f t ^ 2 ∂ν) =
      ∫ t, (8 + (k - 10) * s t) * f t ^ 2 ∂ν := by
  intro ν s
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have h₁ : Integrable (fun t => (8 - 10 * s t) * f t ^ 2) ν :=
    self_pair_integrable a ha ((continuousOn_const.sub (continuousOn_const.mul cs)).mul (hf.pow 2))
  have h₂ : Integrable (fun t => k * (s t * f t ^ 2)) ν :=
    self_pair_integrable a ha (continuousOn_const.mul (cs.mul (hf.pow 2)))
  rw [← integral_const_mul, ← integral_add h₁ h₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  ring

/-- Both series in (ER) on the even subspace. -/
theorem self_zonal_er (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let m := ∫ t, f t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν)
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) * b
    let Q := 6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2
    let h := selfZonalH (selfZonalCoeff ν f)
    HasSum (fun i => h (2 * i + 4) ^ 2) (∫ t, s t * (f t - P t) ^ 2 ∂ν) ∧
    HasSum (fun i : ℕ => ((2 * (i : ℝ) + 6) * (2 * i + 9) - 28) * h (2 * i + 6) ^ 2)
      ((∫ t, D t ^ 2 ∂ν) - ((∫ t, (8 + 18 * s t) * f t ^ 2 ∂ν) - 8 * m ^ 2 - 18 * Q)) := by
  intro ν s m b P Q h
  obtain ⟨hs, ht⟩ := self_zonal_first a ha hf hD hd
  obtain ⟨h₀, h₂⟩ := self_zonal_projected ν f
  obtain ⟨hm, hT⟩ := self_zonal_even_tail (h := h) (m := m) (Q := Q) hs ht
    (fun j hj => (self_zonal_even a ha he j hj).2) h₀ h₂
  have hΔ : (∫ t, s t * (f t - P t) ^ 2 ∂ν) = (∫ t, s t * f t ^ 2 ∂ν) - Q :=
    (self_even_projection a ha hf).2.2.2.2.1
  have hV : (∫ t, (8 - 10 * s t) * f t ^ 2 ∂ν) + 28 * (∫ t, s t * f t ^ 2 ∂ν) =
      ∫ t, (8 + 18 * s t) * f t ^ 2 ∂ν := by
    have hv := potential a ha hf 28
    rw [show (28 : ℝ) - 10 = 18 by norm_num] at hv
    exact hv
  rw [hΔ, ← hV]
  refine ⟨hm, ?_⟩
  convert! hT using 1
  ring!

/-- The odd remainder for profiles orthogonal to signed height. -/
theorem self_zonal_odd_remainder (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let h := selfZonalH (selfZonalCoeff ν f)
    (∫ t, t * f t ∂ν) = 0 →
    HasSum (fun i : ℕ => ((2 * (i : ℝ) + 5) * (2 * i + 8) - 18) * h (2 * i + 5) ^ 2)
      ((∫ t, D t ^ 2 ∂ν) - (∫ t, (8 + 8 * s t) * f t ^ 2 ∂ν)) := by
  intro ν s h hperp
  obtain ⟨hs, ht⟩ := self_zonal_first a ha hf hD hd
  have hT := self_zonal_odd_tail (h := h) hs ht
    (fun j hj => (self_zonal_odd a ha he j hj).2) (self_zonal_perp ν f hperp)
  have hV : (∫ t, (8 - 10 * s t) * f t ^ 2 ∂ν) + 18 * (∫ t, s t * f t ^ 2 ∂ν) =
      ∫ t, (8 + 8 * s t) * f t ^ 2 ∂ν := by
    have hv := potential a ha hf 18
    rw [show (18 : ℝ) - 10 = 8 by norm_num] at hv
    exact hv
  rw [← hV, ← sub_sub]
  exact hT

end HarmonicMap
