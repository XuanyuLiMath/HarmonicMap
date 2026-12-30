module

public import HarmonicMap.SixSphere.SelfLFRow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Both input columns of the source on the mean

III.6A.4 and III.6B.1 of `main.tex`. The two scalar choices in (EV1)
recover the exact coefficient vectors of (EC6), after the derivative
has been moved to the linear field.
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

private theorem lf_vectors (b v : 𝔽) (t : ℝ) :
    selfLAU b v t = selfLFU 1 0 t • b + selfLFU 0 1 t • v ∧
    selfLAM b v t = selfLFM 1 0 t • b + selfLFM 0 1 t • v ∧
    selfLAG b v t = selfLFG 1 0 t • b + selfLFG 0 1 t • v ∧
    selfPairD b v t = selfLFD 1 0 t • b + selfLFD 0 1 t • v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [selfLAU, selfLFU]
  · simp [selfLAM, selfLFM]
  · unfold selfLAG selfPairDOne selfPairP selfLFG
    module
  · simp [selfPairD, selfLFD]

/-- The two columns of K, including the transpose sign of the skew row. -/
theorem self_lf_columns (b v F : 𝔽) (t h : ℝ) (S N : 𝕄) (h' : ℝ) (S' N' : 𝕄)
    (hs : Sᵀ = S) (hn : Nᵀ = -N) (hs' : S'ᵀ = S') (hn' : N'ᵀ = -N') :
    selfLFForm b v F t h S N h' S' N' =
      ⟪selfLFColumn 1 0 t h S N h' S' N' b + selfLFColumn 0 1 t h S N h' S' N' v, F⟫ := by
  obtain ⟨hU, hM, hG, hD⟩ := lf_vectors b v t
  rw [inner_add_left, self_lf_row 1 0 t h S N h' S' N' b F hs hn hs' hn',
    self_lf_row 0 1 t h S N h' S' N' v F hs hn hs' hn', selfLFForm, hU, hM, hG, hD]
  simp only [selfLAZeroRow, inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
    inner_zero_left]
  ring

end HarmonicMap
