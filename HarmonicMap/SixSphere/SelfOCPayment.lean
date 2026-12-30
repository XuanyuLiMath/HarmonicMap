module

public import HarmonicMap.SixSphere.SelfOCSum
public import HarmonicMap.SixSphere.SelfOCOnePair
public import HarmonicMap.SixSphere.SelfECRaw
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The odd comparison before allocating the round weights

III.5D.2 of `main.tex`. Apply (OC1) after moving the derivative of
the cubic, and identify the cost with the excess above degree three.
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

/-- The original raw pairing against degrees two and three, with its three payments. -/
theorem self_oc_payment (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {B D X Y : ℝ → 𝓑}
    (cB : ContinuousOn B (Icc (-1) 1)) (cD : ContinuousOn D (Icc (-1) 1))
    (cX : ContinuousOn X (Icc (-1) 1)) (cY : ContinuousOn Y (Icc (-1) 1))
    (hB : ∀ t k, B t k ∈ sphericalHarmonic 5 2)
    (hD : ∀ t k, D t k ∈ sphericalHarmonic 5 3)
    (h₀ : B 0 = 0)
    (dB : ∀ t ∈ Ioo (-1) 1, HasDerivAt B ((1 - t ^ 2)⁻¹ • X t) t)
    (dD : ∀ t ∈ Ioo (-1) 1, HasDerivAt D ((1 - t ^ 2)⁻¹ • Y t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let I := fun t => selfPairRaw 2 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (B t) (D t) (X t) (Y t)
    let H := fun t => ∑ k, ‖B t k‖ ^ 2
    let K := fun t => ∑ k, ‖D t k‖ ^ 2
    let F := fun t => ((∑ k, ‖X t k‖ ^ 2) + (12 - 24 * s t) * H t) / s t
    Integrable I ν ∧ Integrable H ν ∧ Integrable K ν ∧ Integrable F ν ∧
      |∫ t, I t ∂ν| ≤ (13.5 * g + 2.40) * (∫ t, H t ∂ν) +
        1.44 * g * (∫ t, F t ∂ν) + (19 + 41 * τ) * (∫ t, K t ∂ν) := by
  intro ν s r τ g J M I H K F
  let R := fun t => X t - (1 / t) • B t + (3 * t) • B t
  let L := fun t => (∑ k, ‖R t k‖ ^ 2) / s t
  let P := fun t => selfPairLeft 2 t 1 (J t) (M t) (selfPairDOne b v t)
    (selfPairD b v t) (selfPairP b v t) (B t) (D t) (X t)
  obtain ⟨iI, iP, he⟩ : Integrable I ν ∧ Integrable P ν ∧
      (∫ t, P t ∂ν) = ∫ t, I t ∂ν := self_ec_raw a ha 2 1 b v cB cD cX cY dB dD
  obtain ⟨iF, iL, hF⟩ : Integrable F ν ∧ Integrable L ν ∧
      (∫ t, L t ∂ν) = ∫ t, F t ∂ν := self_oc_sum a ha cB cX h₀ dB
  have iH : Integrable H ν := self_pair_integrable a ha
    (continuousOn_finsetSum _ fun k _ => (continuousOn_pi.mp cB k).norm.pow 2)
  have iK : Integrable K ν := self_pair_integrable a ha
    (continuousOn_finsetSum _ fun k _ => (continuousOn_pi.mp cD k).norm.pow 2)
  refine ⟨iI, iH, iK, iF, ?_⟩
  rw [← he, ← hF, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have iu := iH.const_mul (13.5 * g + 2.40)
  have iw := iL.const_mul (1.44 * g)
  have iv := iK.const_mul (19 + 41 * τ)
  have ic : Integrable (fun t => (13.5 * g + 2.40) * H t + 1.44 * g * L t) ν := iu.add iw
  rw [← integral_add iu iw, ← integral_add ic iv]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae iP.abs (ic.add iv) ?_)
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have hr : 0 < r t := Real.sqrt_pos.mpr ht
  have hs : r t ^ 2 = s t := Real.sq_sqrt ht.le
  have hr' : r t ≤ 1 := by unfold s at hs; nlinarith only [hs, sq_nonneg t]
  have hz : t ^ 2 = 1 - r t ^ 2 := by unfold s at hs; linarith only [hs]
  refine (self_oc_one_pair b v hr hr' hz (hB t) (hD t) (X t)).trans_eq ?_
  change (13.5 * g + 2.40) * H t + 1.44 * g / r t ^ 2 * (∑ k, ‖R t k‖ ^ 2) +
    (19 + 41 * τ) * K t =
    (13.5 * g + 2.40) * H t + 1.44 * g * L t + (19 + 41 * τ) * K t
  rw [hs]
  unfold L
  ring

end HarmonicMap
