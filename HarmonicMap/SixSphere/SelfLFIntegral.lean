module

public import HarmonicMap.SixSphere.SelfLFRight
public import HarmonicMap.SixSphere.SelfLAZeroIntegral
public import HarmonicMap.SixSphere.SelfPairHTTwo
import Mathlib.Tactic.FunProp

/-!
# Transferring the derivative off the even average

III.6A.4 and III.6B.1 of `main.tex`. Use (HT2) on the full linear
input and cancel the common fixed term. This leaves the source
on the average in (EV1).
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

/-- Moving the derivative off the mean in (EC6) preserves the signed integral. -/
theorem self_lf_integral (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    (h₀ : ℝ) (S₀ : 𝕄) (hs : S₀ᵀ = S₀) (htr : S₀.trace = 0)
    (A C : ℝ → 𝔽) (O R : ℝ → 𝕄)
    {x y X Y : ℝ → 𝓑}
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ k, ⇑(x t k) =ᵐ[σ] fun _ => A t k) ∧
      (∀ k, ⇑(X t k) =ᵐ[σ] fun _ => C t k) ∧
      (∀ k, ⇑(y t k) =ᵐ[σ] fun η => toEuclideanLin (O t) (η : 𝔽) k) ∧
      (∀ k, ⇑(Y t k) =ᵐ[σ] fun η => toEuclideanLin (R t) (η : 𝔽) k)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun t => selfLAZeroHigh b v (A t) (C t) t (h₀ - selfAKTrace (O t))
      (selfAKSym (O t) - S₀) (selfAKSkew (O t))
    let W := fun t => selfLFForm b v (A t) t (h₀ - selfAKTrace (O t))
      (selfAKSym (O t) - S₀) (selfAKSkew (O t)) (-selfAKTrace (R t)) (selfAKSym (R t))
      (selfAKSkew (R t))
    Integrable W ν ∧ (∫ t, H t ∂ν) = ∫ t, W t ∂ν := by
  intro ν H W
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
  let M := selfLAM b v
  let F := fun t => selfPairRaw 0 t (J t) (M t) (selfPairDOne b v t)
    (selfPairD b v t) (selfPairP b v t) (x t) (y t) (X t) (Y t)
  let L := fun t => selfLAZeroLow b v (A t) t h₀ S₀
  have hJ : ContinuousOn J (Icc (-1) 1) := by
    unfold J selfWJCoeffB selfWJCoeffV selfWJD r
    fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := by
    unfold M selfLAM selfOCFiveMB selfOCFiveMV
    fun_prop
  let Z := fun t => selfPairRight 0 t 0 (J t) (M t) (selfPairDOne b v t) (selfPairD b v t)
    (selfPairP b v t) (x t) (y t) (Y t)
  obtain ⟨-, iL, -, eF⟩ := self_la_zero_integral a ha b v h₀ S₀ hs htr A C O hx hy hX hY hdx hdy
    (fun t ht => ⟨(h t ht).1, (h t ht).2.1, (h t ht).2.2.1⟩)
  obtain ⟨-, -, iZ, -, -, eZ, -⟩ := self_pair_ht_two a ha 0 0 b v hJ hM hx hy hX hY hdx hdy
  have he : (fun t => Z t - L t) =ᵐ[ν] W := by
    filter_upwards [(self_angular_poles a ha).1] with t h₁
    have ht : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp h₁).le)
    obtain ⟨h₂, -, h₃, h₄⟩ := h t ht
    change Z t - L t = W t
    have hp := self_lf_right b v (A t) (O t) (R t) h₂ h₃ h₄ ht
    dsimp only at hp
    rw [self_lf_split b v _ t _ h₀ _ _ S₀] at hp
    exact sub_eq_iff_eq_add.mpr (hp.trans (add_comm _ _))
  change Integrable L ν at iL
  change Integrable Z ν at iZ
  change (∫ t, Z t ∂ν) = ∫ t, F t ∂ν at eZ
  change (∫ t, F t ∂ν) = (∫ t, L t ∂ν) + ∫ t, H t ∂ν at eF
  refine ⟨(iZ.sub iL).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_sub iZ iL, eZ, eF, add_sub_cancel_left]

end HarmonicMap
