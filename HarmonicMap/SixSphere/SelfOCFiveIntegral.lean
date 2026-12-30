module

public import HarmonicMap.SixSphere.SelfOCFivePoint
public import HarmonicMap.SixSphere.SelfOCFivePrices
public import HarmonicMap.SixSphere.SelfOCFiveRaw
public import HarmonicMap.SixSphere.SelfOCFiveCorrection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd pairing from degree zero to one

III.5E.2 of `main.tex`. Move the derivative to degree one,
center the trace against the odd mean and apply (OH1).
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓑" => (Fin 6 → 𝓛)

/-- The estimate (5E.2) with the explicit trace budget of (OH). -/
theorem self_oc_five_integral (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {x y X Y : ℝ → 𝓑}
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t)
    {O E : ℝ → 𝕄} (co : ContinuousOn O (Icc (-1) 1)) (ce : ContinuousOn E (Icc (-1) 1))
    (ho : ∀ t ∈ Icc (-1) 1, O (-t) = -O t)
    (dO : ∀ t ∈ Ioo (-1) 1, HasDerivAt O ((1 - t ^ 2)⁻¹ • E t) t)
    {F : ℝ → 𝔽} (cf : ContinuousOn F (Icc (-1) 1))
    (hf : (∫ t, t • F t ∂(μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))) = 0)
    (h₀ : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(x t k) =ᵐ[σ] fun _ => F t k)
    (h₁ : ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ k, ⇑(y t k) =ᵐ[σ] fun η => Matrix.toEuclideanLin (O t) (η : 𝔽) k) ∧
      (∀ k, ⇑(Y t k) =ᵐ[σ] fun η => Matrix.toEuclideanLin (E t) (η : 𝔽) k))
    {q n : ℝ} (hq : 0 < q) (hn : 0 < n) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let I := fun t => selfPairRaw 0 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (y t) (X t) (Y t)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let h := 0.018 + 0.013 * min g 3
    let d := g / 4 * (1 / q + max (1 / h) (1 / n))
    let A := fun t => 5 / 36 * (‖selfOCFiveSB t (r t) (O t) (E t)‖ ^ 2 / 20 +
      ‖selfOCFiveSV t (r t) (O t) (E t)‖ ^ 2 / 280)
    let B := fun t => 1 / 12 * (‖selfOCFiveNB t (r t) (O t) (E t)‖ ^ 2 / 20 +
      ‖selfOCFiveNV t (r t) (O t) (E t)‖ ^ 2 / 280)
    let H := fun t => selfAKTrace (O t)
    let c := 7 * (∫ t, t * H t ∂ν)
    let R := fun t => H t - c * t
    let K := fun t => selfAKTrace (E t) - s t * dslope H 0 t
    let T := fun t => (6.3536 + 1.14 * s t) * K t ^ 2 + 0.60 * g * (K t ^ 2 / s t) +
      (selfOHW (r t) - 1 + 2.68 * g) * H t ^ 2 - 24.5 * R t ^ 2 - 2.26 * c ^ 2 * t ^ 2
    Integrable I ν ∧ Integrable A ν ∧ Integrable B ν ∧ Integrable T ν ∧
      |∫ t, I t ∂ν| ≤ q * (∫ t, A t ∂ν) + n * (∫ t, B t ∂ν) +
        (∫ t, T t ∂ν) + d * (∫ t, ‖F t‖ ^ 2 ∂ν) := by
  intro ν s r J M I g h d A B H c R K T
  let L := fun t => selfPairRight 0 t 0 (J t) (M t) (selfPairDOne b v t)
    (selfPairD b v t) (selfPairP b v t) (x t) (y t) (Y t)
  let C := fun t => (selfOHB (r t) * H t - 10 * t * (19 - 6 * r t ^ 2) * K t -
        487 * c * t) ^ 2 / 720 + (selfOHV (r t) * H t - 160 * t * K t + 1155 * c * t) ^ 2 / 10080
  let Z := fun t => t * selfOCFiveForm b (F t) 0 0 (487 * c) +
    t * selfOCFiveForm v (F t) 0 0 (-1155 * c)
  have hg : 0 ≤ g := by unfold g; positivity
  have hh : 0 < h := by
    have hm : 0 ≤ min g 3 := le_min hg (by norm_num)
    unfold h
    positivity
  obtain ⟨iI, iL, eL⟩ : Integrable I ν ∧ Integrable L ν ∧
      (∫ t, L t ∂ν) = (∫ t, I t ∂ν) := self_oc_five_raw a ha b v hx hy hX hY hdx hdy
  obtain ⟨eH, iA, iB, iC, iT, ht⟩ : H 0 = 0 ∧ Integrable A ν ∧ Integrable B ν ∧
      Integrable C ν ∧ Integrable T ν ∧ h * (∫ t, C t ∂ν) ≤ ∫ t, T t ∂ν :=
    self_oc_five_prices a ha co ce ho dO hg
  obtain ⟨iZ, eZ⟩ : Integrable Z ν ∧ (∫ t, Z t ∂ν) = 0 :=
    self_oc_five_correction a ha cf b v c hf
  have iF : Integrable (fun t => ‖F t‖ ^ 2) ν := self_pair_integrable a ha (cf.norm.pow 2)
  refine ⟨iI, iA, iB, iT, ?_⟩
  rw [← eL]
  refine self_oc_five_integrate iL iZ iA iB iC iF eZ ht ?_
  filter_upwards [(self_angular_poles a ha).1] with t hs
  have hm : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have ek : t * K t = t * selfAKTrace (E t) - (1 - t ^ 2) * selfAKTrace (O t) := by
    have hk : t * dslope H 0 t = selfAKTrace (O t) := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero eH t
    unfold K s
    rw [mul_sub, mul_left_comm t (1 - t ^ 2), hk]
  exact self_oc_five_point b v (F t) (O t) (E t) (h₀ t hm) (h₁ t hm).1 (h₁ t hm).2
    (Real.sq_sqrt hs.le) ek c hq hh hn

end HarmonicMap
