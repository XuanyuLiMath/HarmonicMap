module

public import HarmonicMap.SixSphere.SelfLAZeroRight
public import HarmonicMap.SixSphere.SelfLAPlace
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp

/-!
# The integral of the first signed pair

III.6A.3–4 of `main.tex`. Split the first term of (6A.1) at a fixed
symmetric, trace-free matrix and a fixed scalar trace deficit.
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

/-- The constant integral and the three matrix terms of (EC6) for general profiles. -/
theorem self_la_zero_integral (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    (h₀ : ℝ) (S₀ : 𝕄) (hs : S₀ᵀ = S₀) (htr : S₀.trace = 0)
    (A C : ℝ → 𝔽) (O : ℝ → 𝕄)
    {x y X Y : ℝ → 𝓑}
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ k, ⇑(x t k) =ᵐ[σ] fun _ => A t k) ∧
      (∀ k, ⇑(X t k) =ᵐ[σ] fun _ => C t k) ∧
      (∀ k, ⇑(y t k) =ᵐ[σ] fun η => toEuclideanLin (O t) (η : 𝔽) k)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := selfLAM b v
    let F := fun t => selfPairRaw 0 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (y t) (X t) (Y t)
    let L := fun t => selfLAZeroLow b v (A t) t h₀ S₀
    let H := fun t => selfLAZeroHigh b v (A t) (C t) t (h₀ - selfAKTrace (O t))
      (selfAKSym (O t) - S₀) (selfAKSkew (O t))
    Integrable F ν ∧ Integrable L ν ∧ Integrable H ν ∧
      (∫ t, F t ∂ν) = (∫ t, L t ∂ν) + ∫ t, H t ∂ν := by
  intro ν r J M F L H
  have hJ : ContinuousOn J (Icc (-1) 1) := by
    unfold J selfWJCoeffB selfWJCoeffV selfWJD r
    fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := by
    unfold M selfLAM selfOCFiveMB selfOCFiveMV
    fun_prop
  let K := Real.sqrt 6 • S₀ - h₀ • (1 : 𝕄)
  obtain ⟨y₀, hy₀, iF, iR, iH, he⟩ := self_la_place a ha b v hJ hM hx hy hX hY hdx hdy K
  have hae : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)
  let R₀ := fun t => selfPairRight 0 t 0 (J t) (M t) (selfPairDOne b v t)
    (selfPairD b v t) (selfPairP b v t) (x t) y₀ 0
  let I := fun t w => selfPairLeft 0 t 0 (J t) (M t) (selfPairDOne b v t)
    (selfPairD b v t) (selfPairP b v t) (x t) w (X t)
  have er : R₀ =ᵐ[ν] L := by
    filter_upwards [hae] with t ht
    exact self_la_zero_right b v (A t) h₀ S₀ hs htr (h t ht).1 hy₀ ht
  have eh : (fun t => I t (y t) - I t y₀) =ᵐ[ν] H := by
    filter_upwards [hae] with t ht
    obtain ⟨e₁, e₂, e₃⟩ := h t ht
    obtain ⟨hk, hsk, hnk⟩ := self_la_zero_frame h₀ S₀ hs htr
    change selfAKTrace K = h₀ at hk
    change selfAKSym K = S₀ at hsk
    change selfAKSkew K = 0 at hnk
    have hf (w : 𝓑) (T : 𝕄) (hw : ∀ k, ⇑(w k) =ᵐ[σ] fun η =>
        toEuclideanLin T (η : 𝔽) k) :
        I t w = selfLAZeroHigh b v (A t) (C t) t (-selfAKTrace T) (selfAKSym T)
          (selfAKSkew T) :=
      self_la_zero_left b v (A t) (C t) T e₁ e₂ hw ht
    rw [hf _ _ e₃, hf _ K hy₀, hk, hsk, hnk]
    exact self_la_zero_sub ..
  refine ⟨iF, iR.congr er, iH.congr eh, he.trans ?_⟩
  exact congrArg₂ (· + ·) (integral_congr_ae er) (integral_congr_ae eh)

end HarmonicMap
