module

public import HarmonicMap.SixSphere.SelfWHOneSpectral
public import HarmonicMap.SixSphere.SelfWHOneShift
public import HarmonicMap.SixSphere.SelfWHOneHeight
public import HarmonicMap.SixSphere.SelfWHOneMultiply
import Mathlib.Tactic.Linarith

/-!
# The odd projected derivative estimate

III.4F.1 of `main.tex`. The exact input energy and the upper estimate on the
height multiple have opposite signs in the lower bound of (WH4).
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Bound the weighted derivative expression in terms of total and cubic masses. -/
theorem self_wh_one_energy {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) {V D : ℕ → ℝ → 𝓗}
    (hv : ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, V i t = (sphericalHarmonic 5 i).starProjection (U t)) ∧
      ContinuousOn (V i) (Icc (-1) 1) ∧ ContinuousOn (D i) (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (V i) ((1 - t ^ 2)⁻¹ • D i t) t)
    {p : ℕ → 𝓛} {W : ℕ → ℝ → 𝓗}
    (hW : ∀ j, selfCylProfile e ((sphericalHarmonic 6 j).starProjection φ) (W j))
    (hp : ∀ j, p j ∈ sphericalHarmonic 6 j)
    (hw : ∀ j, selfCylProfile e (p j) (fun t => (sphericalHarmonic 5 1).starProjection (W j t)))
    (hz : ∀ i, p (2 * i) = 0) (h₁ : p 1 = 0) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun z => (‖D 1 z‖ ^ 2 + 5 * ‖V 1 z‖ ^ 2) / (1 - z ^ 2)
    let P := ∫ z, ‖V 1 z‖ ^ 2 ∂ν
    HasSum (fun j => ‖p j‖ ^ 2) P → Integrable A ν →
    HasSum (fun j => sphericalEigenvalue 6 j * ‖p j‖ ^ 2) (∫ z, A z ∂ν) →
    Integrable (fun z => (1 - z ^ 2) * A z) ν ∧
      60 * P + 10 * (P - ‖p 3‖ ^ 2) ≤
        7.0376 * (∫ z, (1 - z ^ 2) * A z ∂ν) + 0.6763 * (∫ z, A z ∂ν) -
          58.24 * P + 8.25 * (∫ z, ‖z • V 1 z‖ ^ 2 ∂ν) := by
  intro a ν A P hm ia he
  obtain ⟨U', q, hU, hq, hu, h₀, hM, iH, S, hS, hle⟩ :=
    self_wh_one_multiply (V := V) (D := D) h hv
  have hs := self_wh_one_shift hW hp hw hU hq hu
  have hb := self_wh_one_spectral (fun j => ‖p j‖) (fun j => ‖q j‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun i => by rw [hz, norm_zero])
    (by rw [h₁, norm_zero]) (by rw [h₀, norm_zero]) hs hm he hM hS hle
  obtain ⟨-, cv, cd, dv⟩ := hv 1
  obtain ⟨hi, hd⟩ := self_wh_one_height a (e.norm_eq_one _) cv cd dv ia iH
  exact ⟨hi, by unfold A; rw [hd]; exact hb⟩

end HarmonicMap
