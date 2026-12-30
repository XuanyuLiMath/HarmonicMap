module

public import HarmonicMap.SixSphere.SelfLGScalar
public import HarmonicMap.SixSphere.SelfLGSkew
public import HarmonicMap.SixSphere.SelfLGEntries
public import HarmonicMap.SixSphere.SelfLGMatrix
public import HarmonicMap.SixSphere.SelfLEMat
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# The skew row of (EV2)

III.6B.1 and III.6C.1 of `main.tex`. Apply the scalar comparison to each
matrix entry and sum in the Frobenius norm.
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

/-- The integrated skew estimate in (EV2). -/
theorem self_lg_skew_row (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → 𝕄}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t)
    (hd : ∀ t ∈ Ioo (-1) 1, ∀ i j,
      HasDerivAt (fun z => W z i j) (D t i j / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let B := fun t => 6.3536 + 1.14 * s t
    let E := (∫ t, B t * ‖D t‖ ^ 2 ∂ν) - 50.2 * (∫ t, ‖W t‖ ^ 2 ∂ν) -
      13.5 * (∫ t, s t * ‖W t‖ ^ 2 ∂ν)
    let H := fun b v t => selfLFSkew b v t (W t) (D t)
    (∀ i j, (∫ t, Real.sqrt (s t) * W t i j ∂ν) = 0) →
    ContinuousOn (H 1 0) (Icc (-1) 1) → ContinuousOn (H 0 1) (Icc (-1) 1) →
      (∫ t, ‖H 1 0 t‖ ^ 2 ∂ν) / 20 + (∫ t, ‖H 0 1 t‖ ^ 2 ∂ν) / 280 ≤
        8.30 * 0.12 * E + ∫ t, selfLGSkew (t ^ 2) * ‖W t‖ ^ 2 ∂ν := by
  intro ν s B E H h₀ hh hk
  have hp : Continuous selfLGSkew := by unfold selfLGSkew; fun_prop
  apply self_lg_matrix a ha 0.12 hw hD hh hk hp
  intro i j
  have hj (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : W (-t) i j = W t i j := by rw [he t ht]
  exact self_lg_scalar a ha (-1) 2 (-1) 2 240 0.12 selfLGSkew hp (by norm_num) (by norm_num)
    self_lg_skew (self_le_mat_entry hw i j) (self_le_mat_entry hD i j) hj
    (fun t ht => hd t ht i j) (fun b v t => H b v t i j) (h₀ i j)
    (fun b v t => self_lg_n b v t (W t) (D t) i j)

end HarmonicMap
