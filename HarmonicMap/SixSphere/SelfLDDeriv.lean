module

public import HarmonicMap.SixSphere.SelfLDRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Moving the height factor outside the six rows

III.6A.5 of `main.tex`. The derivative column in (6A.3) has
one common height factor. The adjoint reverses its sign.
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

private theorem ld_scale (h : ℝ) (S N : 𝕄) (c q : ℝ) (H A : 𝔽) (y : 𝓑) :
    selfLBFull S N h 0 0 (q • H) c (q • A) y =
      q * selfLBFull S N h 0 0 H c A y := by
  obtain ⟨a, b, l, w, ha, hb, hl, hw⟩ := self_lb_maps y
  simp only [selfLBFull, selfLBSource, selfLBCoeffA, selfLBCoeffB, selfLBCoeffD, ← ha, ← hb,
    ← hl, ← hw, map_add, map_sub, map_smul, map_zero, smul_eq_mul]
  ring

/-- The D column of (6A.3) with either signed height as factor. -/
theorem self_ld_deriv (b v : 𝔽) (h : ℝ) (S N : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hn : Nᵀ = -N) (t q : ℝ) (y : 𝓑) :
    let c := selfLBGammaVar t
    let D := selfPairD b v t
    selfLBFull S N h 0 0 ((2 * q) • D) c ((-(2 * q * c)) • D) y =
      q * selfLDDeriv b v h S N t y := by
  intro c D
  have h₁ : (2 * q) • D = q • (2 : ℝ) • D := by module
  have h₂ : (-(2 * q * c)) • D = q • (-2 * c) • D := by module
  have h₃ : (-3 * Real.sqrt 3) • (-2 * c) • D = (-2 * selfLCNu t) • D := by
    rw [(self_lc_weight t).1]
    unfold c
    module
  rw [h₁, h₂, ld_scale, self_ld_rows h S N hs ht hn 0 0 _ _ t, h₃]
  rfl

/-- With the derivative on the quadratic, the dual column and the reversed D column. -/
theorem self_ld_dual (b v : 𝔽) (h : ℝ) (S N : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hn : Nᵀ = -N) (t : ℝ) (y Y : 𝓑) :
    selfLBVarying b v h S N t y Y = selfLDDual b v h S N t y Y := by
  let c := selfLBGammaVar t
  let K := (12 : ℝ) • selfPairDOne b v t - selfPairP b v t
  have he : (-3 * Real.sqrt 3) • c • K = selfLDADual b v t := by
    rw [smul_smul, selfLDADual, (self_lc_weight t).1]
  have hd := self_ld_deriv b v h S N hs ht hn t (-t) Y
  dsimp only at hd
  rw [mul_neg, neg_mul, neg_neg, neg_mul] at hd
  dsimp only [selfLBVarying, selfLDDual]
  rw [self_ld_rows h S N hs ht hn _ _ _ _ t, he, hd, sub_eq_add_neg]

end HarmonicMap
