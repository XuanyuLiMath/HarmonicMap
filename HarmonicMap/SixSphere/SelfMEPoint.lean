module

public import HarmonicMap.Defs.SelfME
public import HarmonicMap.SixSphere.SelfMEAction
public import HarmonicMap.SixSphere.SelfMEColumn
public import HarmonicMap.SixSphere.SelfLUPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing three fractions of the projected columns

III.6B.4 of `main.tex`. Complete a square in each of the
trace, symmetric and skew rows at the same height.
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem me_split (x y z h : ℝ) (S N : 𝕄) (b F : 𝔽) :
    ⟪selfMEAct x y z h S N b, F⟫ =
      x * ⟪h • b, F⟫ + y * ⟪Real.sqrt (6 / 5) • toEuclideanLin S b, F⟫ -
        z * ⟪Real.sqrt 2 • toEuclideanLin N b, F⟫ := by
  simp only [selfMEAct, selfLEAct, map_smul, LinearMap.smul_apply, inner_sub_left,
    inner_add_left, real_inner_smul_left]
  ring

/-- Pointwise credit from the three rows of (EV1), with arbitrary real fractions. -/
theorem self_me_point (b v F : 𝔽) (w C x y z h k : ℝ) (hw : 1 < w) (hc : 0 < C)
    (S N T R : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (hn : Nᵀ = -N)
    (hs' : Tᵀ = T) (ht' : T.trace = 0) (hn' : Rᵀ = -R) :
    -(20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) / (4 * C) * selfLEPair w h k S N T R ≤
      selfMEFactor w C x y z * ‖F‖ ^ 2 + selfMEPair b v F x y z h k S N T R := by
  obtain ⟨h₁, h₂, h₃⟩ := self_me_action b h S N hs ht hn
  obtain ⟨k₁, k₂, k₃⟩ := self_me_action v k T R hs' ht' hn'
  obtain ⟨hw₀, hu, hv⟩ := self_lu_uv hw
  have h₀ := self_me_column b v _ _ F x (sq_nonneg _) (sq_nonneg _) hc hw₀ h₁ k₁
  have hS := self_me_column b v _ _ F y (sq_nonneg _) (sq_nonneg _) hc
    (zero_lt_one.trans hu) h₂ k₂
  have hN := self_me_column b v _ _ F (-z) (sq_nonneg _) (sq_nonneg _) hc
    (zero_lt_one.trans hv) h₃ k₃
  simp only [inner_add_left, neg_sq] at h₀ hS hN
  simp only [selfMEFactor, selfMEPair, selfLEPair, selfLEPrice, inner_add_left, me_split]
  linarith only [h₀, hS, hN]

end HarmonicMap
