module

public import HarmonicMap.SixSphere.SelfOCFourModes
public import HarmonicMap.SixSphere.SelfOCThreeWeights
public import HarmonicMap.SixSphere.SelfOCThree
public import HarmonicMap.SixSphere.SelfECRaw
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The odd one-to-two comparison with its radial remainder

III.5E.1 of `main.tex`. Apply (OC3) after moving the derivative of the
quadratic. Keep the remaining energy in (OC4) on the left.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

local notation "𝓑" => (Fin 6 → 𝓛)

/-- The cost of the odd pairing and (OC4) together, before the round spectral estimate. -/
theorem self_oc_three_integral (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {B D X Y : ℝ → 𝓑}
    (cB : ContinuousOn B (Icc (-1) 1)) (cD : ContinuousOn D (Icc (-1) 1))
    (cX : ContinuousOn X (Icc (-1) 1)) (cY : ContinuousOn Y (Icc (-1) 1))
    (hB : ∀ t k, B t k ∈ sphericalHarmonic 5 1)
    (hD : ∀ t k, D t k ∈ sphericalHarmonic 5 2)
    (hX : ∀ t k, X t k ∈ sphericalHarmonic 5 1)
    (h₀ : B 0 = 0)
    (dB : ∀ t ∈ Ioo (-1) 1, HasDerivAt B ((1 - t ^ 2)⁻¹ • X t) t)
    (dD : ∀ t ∈ Ioo (-1) 1, HasDerivAt D ((1 - t ^ 2)⁻¹ • Y t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let I := fun t => selfPairRaw 1 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (B t) (D t) (X t) (Y t)
    let L := fun t => (selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (B t k))
    let A := fun t => (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (D t k))
    let U := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (D t k))
    let H := fun t => ‖L t‖ ^ 2
    let W := fun t => selfOCZ (r t) * ‖A t‖ ^ 2 +
      (selfOCZ (r t) + 6.12 + 12.67 * s t) *
        ((∑ k, ‖D t k‖ ^ 2) - ‖A t‖ ^ 2 - ‖U t‖ ^ 2) + selfOCY (r t) * ‖U t‖ ^ 2
    let N := fun t => ∑ k, ‖B t k‖ ^ 2
    let K := fun t => X t - (1 / t) • B t + t • B t
    let T := fun t => ((∑ k, ‖X t k‖ ^ 2) + 5 * N t) / s t
    let R := fun t => (1.43 + 1.375 * t ^ 2 / s t) * (N t - H t) +
      (3.28 + 1.175 * t ^ 2 / s t) * H t + 0.60 / s t * (∑ k, ‖K t k‖ ^ 2)
    Integrable I ν ∧ Integrable W ν ∧ Integrable N ν ∧ Integrable T ν ∧ Integrable R ν ∧
      |∫ t, I t ∂ν| + g * (∫ t, R t ∂ν) ≤
        g * ((∫ t, T t ∂ν) - 5.12 * (∫ t, N t ∂ν)) + (∫ t, W t ∂ν) := by
  intro ν s r g J M I L A U H W N K T R
  let C := fun t => (5.35 + 2.2 * t ^ 2 / s t) * (N t - H t) +
    (3.5 + 2.4 * t ^ 2 / s t) * H t +
    0.4 / s t * (∑ k, ‖(X t - (1 / t) • B t + (1.75 * t) • B t) k‖ ^ 2)
  let P := fun t => selfPairLeft 1 t 1 (J t) (M t) (selfPairDOne b v t)
    (selfPairD b v t) (selfPairP b v t) (B t) (D t) (X t)
  obtain ⟨iI, iP, he⟩ : Integrable I ν ∧ Integrable P ν ∧
      (∫ t, P t ∂ν) = ∫ t, I t ∂ν := self_ec_raw a ha 1 1 b v cB cD cX cY dB dD
  obtain ⟨cH, cW⟩ : ContinuousOn H (Icc (-1) 1) ∧ ContinuousOn W (Icc (-1) 1) :=
    self_oc_three_weights cB cD
  have iW : Integrable W ν := self_pair_integrable a ha cW
  obtain ⟨iT, iN, iC, iR, hs⟩ : Integrable T ν ∧ Integrable N ν ∧ Integrable C ν ∧
      Integrable R ν ∧ (∫ t, T t ∂ν) = 5.12 * (∫ t, N t ∂ν) + (∫ t, C t ∂ν) +
        ∫ t, R t ∂ν := self_oc_four_modes a ha cB cX h₀ dB cH
  refine ⟨iI, iW, iN, iT, iR, ?_⟩
  have hi : |∫ t, P t ∂ν| ≤ g * (∫ t, C t ∂ν) + ∫ t, W t ∂ν := by
    rw [← integral_const_mul, ← integral_add (iC.const_mul g) iW]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_ae iP.abs ((iC.const_mul g).add iW) ?_)
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hr : 0 < r t := Real.sqrt_pos.mpr ht
    have hsq : r t ^ 2 = s t := Real.sq_sqrt ht.le
    have hr' : r t ≤ 1 := by unfold s at hsq; nlinarith only [hsq, sq_nonneg t]
    have hz : t ^ 2 = 1 - r t ^ 2 := by unfold s at hsq; linarith only [hsq]
    have hp := self_oc_three b v hr hr' hz (hB t) (hD t) (hX t)
    dsimp only at hp
    rw [← hz, hsq] at hp
    exact hp
  rw [← he, hs]
  linarith only [hi]

end HarmonicMap
