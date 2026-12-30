module

public import HarmonicMap.Defs.SelfLBPair
public import HarmonicMap.SixSphere.SelfLBConstant
public import HarmonicMap.SixSphere.SelfLBVariable
public import HarmonicMap.SixSphere.SelfLAZeroRight
import HarmonicMap.Sphere.ParityParts
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Separating the constant and variable angular sources

III.6A.5 of `main.tex`. Preserve the original signed trace in the
varying matrix and transfer only the derivative of the fixed cubic.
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

/-- Every raw coefficient matrix has a linear representative in the angular spaces. -/
theorem self_lb_represent (O₀ : 𝕄) :
    ∃ x : 𝓑, ∀ k, ⇑(x k) =ᵐ[σ] fun η => toEuclideanLin O₀ (η : 𝔽) k := by
  let g := fun (k : Fin 6) (η : 𝕋) => Matrix.toEuclideanLin O₀ (η : 𝔽) k
  have hg (k : Fin 6) : MemLp (g k) 2 σ :=
    memLp_of_continuous_sphere ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      ((Matrix.toEuclideanLin O₀).continuous_of_finiteDimensional.comp continuous_subtype_val))
  exact ⟨fun k => (hg k).toLp (g k), fun k => (hg k).coeFn_toLp⟩

/-- The signed sources in (6A.1) before integration in the height variable. -/
theorem self_lb_separate (b v : 𝔽) (h₀ : ℝ) (S₀ : 𝕄) (hs : S₀ᵀ = S₀)
    (ht : S₀.trace = 0) (O : 𝕄) {x x₀ y Y : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => toEuclideanLin O (η : 𝔽) k)
    (hx₀ : ∀ k, ⇑(x₀ k) =ᵐ[σ] fun η =>
      toEuclideanLin (Real.sqrt 6 • S₀ - h₀ • (1 : 𝕄)) (η : 𝔽) k)
    (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) (hY : ∀ k, Y k ∈ sphericalHarmonic 5 2)
    {t : ℝ} (hz : t ∈ Icc (-1 : ℝ) 1) :
    let r := Real.sqrt (1 - t ^ 2)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := selfLAM b v t
    let d := selfPairDOne b v t
    let D := selfPairD b v t
    let P := selfPairP b v t
    let T := selfAKSym O - S₀
    let C := selfLBCubic S₀
    selfPairLeft 1 t 0 J M d D P x₀ y 0 -
        selfPairRight 2 t 0 J M d D P y (selfLBGamma t • C) (selfLBGammaT t • C) =
        selfLBFixed b v h₀ S₀ t y ∧
      selfPairRight 1 t 0 J M d D P (x - x₀) y Y -
        selfPairLeft 2 t 0 J M d D P y (selfLBGammaVar t • selfLBCubic T) Y =
        selfLBVarying b v (h₀ - selfAKTrace O) T (selfAKSkew O) t y Y := by
  intro r J M d D P T C
  let K := Real.sqrt 6 • S₀ - h₀ • (1 : 𝕄)
  obtain ⟨e₀, e₁, e₂⟩ := self_la_zero_frame h₀ S₀ hs ht
  change selfAKTrace K = h₀ at e₀
  change selfAKSym K = S₀ at e₁
  change selfAKSkew K = 0 at e₂
  have hU : J + M = selfLAU b v t := self_la_coefficients b v hz
  constructor
  · have h := self_lb_constant K hx₀ J M d D P t (selfLBGamma t) (selfLBGammaT t) hy
    dsimp only at h
    rw [e₀, e₁, e₂, hU] at h
    exact h
  · have he (k : Fin 6) : ⇑((x - x₀) k) =ᵐ[σ] fun η =>
        toEuclideanLin (O - K) (η : 𝔽) k := by
      filter_upwards [hx k, hx₀ k, Lp.coeFn_sub (x k) (x₀ k)] with η h h₀ h₁
      rw [Pi.sub_apply, h₁, Pi.sub_apply, map_sub, LinearMap.sub_apply, PiLp.sub_apply, h, h₀]
    obtain ⟨A, B, H, ha, hb, hh⟩ := self_ak_frame_maps
    have hs' : selfAKSym (O - K) = T := by rw [← ha, map_sub, ha, e₁]
    have hn' : selfAKSkew (O - K) = selfAKSkew O := by rw [← hb, map_sub, hb, e₂, sub_zero]
    have ht' : -selfAKTrace (O - K) = h₀ - selfAKTrace O := by
      rw [← hh, map_sub, hh, e₀, neg_sub]
    have h := self_lb_variable (O - K) he J M d D P t (selfLBGammaVar t) hy hY
    dsimp only at h
    rw [hs', hn', ht', hU] at h
    exact h

end HarmonicMap
