module

public import HarmonicMap.SixSphere.SelfPairDivergence
public import HarmonicMap.SixSphere.SelfPairShift
public import HarmonicMap.SixSphere.SelfPairContinuous
import HarmonicMap.SixSphere.SelfPairIntegral

/-!
# Radial integration of an adjacent angular pair

III.2C.4, `main.tex` lines 11444–11482, (HT2). The radial profiles
are L² arrays. Both placements of the derivative and their average
are integrable and yield the same integral as the raw form.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Equation (HT2), its alternative and its symmetric average. The two parity
choices are δ = 0 and δ = 1. The identity holds for any real shift δ. -/
theorem self_pair_ht_two (a : 𝔼) (ha : ‖a‖ = 1) (i : ℕ) (δ : ℝ) (b v : 𝔽)
    {J M : ℝ → 𝔽} {x y X Y : ℝ → 𝓑}
    (hJ : ContinuousOn J (Icc (-1) 1)) (hM : ContinuousOn M (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let d := selfPairDOne b v
    let D := selfPairD b v
    let P := selfPairP b v
    let F := fun t => selfPairRaw i t (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t) (Y t)
    let L := fun t => selfPairLeft i t δ (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t)
    let R := fun t => selfPairRight i t δ (J t) (M t) (d t) (D t) (P t) (x t) (y t) (Y t)
    let A := fun t => selfPairAverage i t (J t) (M t) (d t) (D t) (x t) (y t) (X t) (Y t)
    Integrable F ν ∧ Integrable L ν ∧ Integrable R ν ∧ Integrable A ν ∧
      (∫ t, L t ∂ν) = (∫ t, F t ∂ν) ∧ (∫ t, R t ∂ν) = (∫ t, F t ∂ν) ∧
      (∫ t, A t ∂ν) = ∫ t, F t ∂ν := by
  intro ν d D P F L R A
  have hF : Integrable F ν :=
    self_pair_integrable a ha (self_pair_raw_continuous i b v hJ hM hx hy hX hY)
  obtain ⟨hv₁, h₁⟩ := self_pair_divergence hx hy hX hY hdx hdy a ha b v
  obtain ⟨hv₂, h₂⟩ := self_pair_divergence hy hx hY hX hdy hdx a ha b v
  obtain ⟨hL, heL⟩ := self_pair_transfer (G := L) hF hv₂ h₂
    ((self_pair_ae a ha).mono fun t ht =>
      self_pair_left i ht δ (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t) (Y t))
  obtain ⟨hR, heR⟩ := self_pair_transfer (G := R) hF hv₁ h₁
    ((self_pair_ae a ha).mono fun t ht =>
      self_pair_right i ht δ (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t) (Y t))
  obtain ⟨hA, heA⟩ := self_pair_mean (H := A) hL hR heL heR
    ((self_pair_ae a ha).mono fun t ht =>
      self_pair_average i ht δ (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t) (Y t))
  exact ⟨hF, hL, hR, hA, heL, heR, heA⟩

end HarmonicMap
