module

public import HarmonicMap.SixSphere.SelfLBSeparate
public import HarmonicMap.SixSphere.SelfLBPlace
public import HarmonicMap.SixSphere.SelfLBShift
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The signed integral against the quadratic mode

III.6A.5 of `main.tex`. Separate both pairs at the same fixed matrix.
Each part now has the same differentiated argument in both terms.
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

private theorem lb_difference {ν : Measure ℝ} {F Q L R H K A B : ℝ → ℝ}
    (hF : Integrable F ν ∧ Integrable L ν ∧ Integrable R ν ∧
      (∫ t, F t ∂ν) = (∫ t, L t ∂ν) + ∫ t, R t ∂ν)
    (hQ : Integrable Q ν ∧ Integrable H ν ∧ Integrable K ν ∧
      (∫ t, Q t ∂ν) = (∫ t, H t ∂ν) + ∫ t, K t ∂ν)
    (h : ∀ᵐ t ∂ν, L t - H t = A t ∧ R t - K t = B t) :
    Integrable F ν ∧ Integrable Q ν ∧ Integrable A ν ∧ Integrable B ν ∧
      (∫ t, F t ∂ν) - (∫ t, Q t ∂ν) = (∫ t, A t ∂ν) + ∫ t, B t ∂ν := by
  obtain ⟨iF, iL, iR, eF⟩ := hF
  obtain ⟨iQ, iH, iK, eQ⟩ := hQ
  have eA : (fun t => L t - H t) =ᵐ[ν] A := h.mono fun _ e => e.1
  have eB : (fun t => R t - K t) =ᵐ[ν] B := h.mono fun _ e => e.2
  refine ⟨iF, iQ, (iL.sub iH).congr eA, (iR.sub iK).congr eB, ?_⟩
  rw [eF, eQ, ← integral_congr_ae eA, ← integral_congr_ae eB,
    integral_sub iL iH, integral_sub iR iK]
  ring

/-- The fixed and varying integrals in the angular part of (EV9) and (6A.3). -/
theorem self_lb_integral (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    (h₀ : ℝ) (S₀ : 𝕄) (hs : S₀ᵀ = S₀) (ht : S₀.trace = 0)
    (O : ℝ → 𝕄) {x y X Y : ℝ → 𝓑}
    (hS : ContinuousOn (fun t => selfAKSym (O t)) (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t)
    (he : ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ k, ⇑(x t k) =ᵐ[σ] fun η => toEuclideanLin (O t) (η : 𝔽) k) ∧
      (∀ k, y t k ∈ sphericalHarmonic 5 2) ∧ (∀ k, Y t k ∈ sphericalHarmonic 5 2)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := selfLAM b v
    let d := selfPairDOne b v
    let D := selfPairD b v
    let P := selfPairP b v
    let T := fun t => selfAKSym (O t) - S₀
    let F := fun t => selfPairRaw 1 t (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t) (Y t)
    let C := fun t => selfLBCubic (selfLBGamma t • S₀ + selfLBGammaVar t • T t)
    let Q := fun t => selfPairLeft 2 t 0 (J t) (M t) (d t) (D t) (P t) (y t) (C t) (Y t)
    let A := fun t => selfLBFixed b v h₀ S₀ t (y t)
    let B := fun t => selfLBVarying b v (h₀ - selfAKTrace (O t)) (T t) (selfAKSkew (O t))
      t (y t) (Y t)
    Integrable F ν ∧ Integrable Q ν ∧ Integrable A ν ∧ Integrable B ν ∧
      (∫ t, F t ∂ν) - (∫ t, Q t ∂ν) = (∫ t, A t ∂ν) + ∫ t, B t ∂ν := by
  intro ν r J M d D P T F C Q A B
  have hJ : ContinuousOn J (Icc (-1) 1) := by
    unfold J selfWJCoeffB selfWJCoeffV selfWJD r
    fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := by
    unfold M selfLAM selfOCFiveMB selfOCFiveMV
    fun_prop
  obtain ⟨x₀, hx₀⟩ := self_lb_represent (Real.sqrt 6 • S₀ - h₀ • (1 : 𝕄))
  have hF := self_lb_place a ha b v hJ hM hx hy hX hY hdx hdy x₀
  have hQ := self_lb_shift a ha b v S₀ hS hy hY hdy
  refine lb_difference hF hQ ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht'
  have hz : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht').le)
  obtain ⟨h₁, h₂, h₃⟩ := he t hz
  exact self_lb_separate b v h₀ S₀ hs ht (O t) h₁ hx₀ h₂ h₃ hz

end HarmonicMap
