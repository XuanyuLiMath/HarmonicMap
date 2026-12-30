module

public import HarmonicMap.SixSphere.SelfLDChange
public import HarmonicMap.SixSphere.SelfLDPoint
public import HarmonicMap.SixSphere.SelfLDCubic
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp

/-!
# Integration of the six varying rows

III.6A.5 of `main.tex`. For a fixed offset, the derivative of the
remainder is that of the original linear coefficient. Apply (6A.2)
to the two pairs with opposite signs.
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

/-- The signed source (6A.3) has the same integral as the quadratic-side pairing. -/
theorem self_ld_integral (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    (h₀ : ℝ) (S₀ : 𝕄) (hs : S₀ᵀ = S₀) (ht : S₀.trace = 0)
    (O R : ℝ → 𝕄) {x y X Y : ℝ → 𝓑}
    (hS : ContinuousOn (fun t => selfAKSym (O t) - S₀) (Icc (-1) 1))
    (hR : ContinuousOn (fun t => selfAKSym (R t)) (Icc (-1) 1))
    (hdS : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun z => selfAKSym (O z) - S₀)
      ((1 - t ^ 2)⁻¹ • selfAKSym (R t)) t)
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t)
    (he : ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ k, ⇑(x t k) =ᵐ[σ] fun η => toEuclideanLin (O t) (η : 𝔽) k) ∧
      (∀ k, ⇑(X t k) =ᵐ[σ] fun η => toEuclideanLin (R t) (η : 𝔽) k) ∧
      (∀ k, y t k ∈ sphericalHarmonic 5 2) ∧ (∀ k, Y t k ∈ sphericalHarmonic 5 2)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let T := fun t => selfAKSym (O t) - S₀
    let F := fun t => selfLDSource b v (h₀ - selfAKTrace (O t)) (T t) (selfAKSkew (O t))
      (-selfAKTrace (R t)) (selfAKSym (R t)) (selfAKSkew (R t)) t (y t)
    let G := fun t => selfLBVarying b v (h₀ - selfAKTrace (O t)) (T t) (selfAKSkew (O t))
      t (y t) (Y t)
    Integrable F ν ∧ Integrable G ν ∧ (∫ t, F t ∂ν) = ∫ t, G t ∂ν := by
  intro ν T F G
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
  let M := selfLAM b v
  have hJ : ContinuousOn J (Icc (-1) 1) := by
    unfold J selfWJCoeffB selfWJCoeffV selfWJD r
    fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := by
    unfold M selfLAM selfOCFiveMB selfOCFiveMV
    fun_prop
  let K := Real.sqrt 6 • S₀ - h₀ • (1 : 𝕄)
  obtain ⟨x₀, hx₀⟩ := self_lb_represent K
  have dx (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun z => x z - x₀) ((1 - t ^ 2)⁻¹ • X t) t := (hdx t ht).sub_const _
  obtain ⟨hC, hE, hdC⟩ := self_ld_cubic hS hR hdS
  refine self_ld_change a ha b v hJ hM (hx.sub continuousOn_const) hy hX hY dx hdy hC hE hdC ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht'
  have hz : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht').le)
  obtain ⟨hx', hX', h₂, h₃⟩ := he t hz
  obtain ⟨e₀, e₁, e₂⟩ := self_la_zero_frame h₀ S₀ hs ht
  change selfAKTrace K = h₀ at e₀
  change selfAKSym K = S₀ at e₁
  change selfAKSkew K = 0 at e₂
  have hrep (k : Fin 6) : ⇑((x t - x₀) k) =ᵐ[σ] fun η =>
      toEuclideanLin (O t - K) (η : 𝔽) k := by
    filter_upwards [hx' k, hx₀ k, Lp.coeFn_sub (x t k) (x₀ k)] with η h h₀ h₁
    rw [Pi.sub_apply, h₁, Pi.sub_apply, map_sub, LinearMap.sub_apply, PiLp.sub_apply, h, h₀]
  obtain ⟨A, B, H, ha, hb, hh⟩ := self_ak_frame_maps
  have hs' : selfAKSym (O t - K) = T t := by rw [← ha, map_sub, ha, e₁]
  have hn' : selfAKSkew (O t - K) = selfAKSkew (O t) := by rw [← hb, map_sub, hb, e₂, sub_zero]
  have ht' : -selfAKTrace (O t - K) = h₀ - selfAKTrace (O t) := by
    rw [← hh, map_sub, hh, e₀, neg_sub]
  have hp := self_ld_point b v (O t - K) (R t) hrep hX' h₂ h₃ hz
  dsimp only at hp
  rw [hs', hn', ht'] at hp
  exact hp

end HarmonicMap
