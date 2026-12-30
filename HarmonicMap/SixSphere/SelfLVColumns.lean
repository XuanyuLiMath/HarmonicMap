module

public import HarmonicMap.SixSphere.SelfLVRows
public import HarmonicMap.SixSphere.SelfLVVectors
public import HarmonicMap.SixSphere.SelfLULinear
import Mathlib.Tactic.Abel

/-!
# Column form of the varying source

III.6B.3 of `main.tex`. The derivative of the linear
part has its factor of height in both input columns.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Decompose the actual source from (6A.3) into the two columns in (6B.4). -/
theorem self_lv_columns (b v : 𝔽) (t h : ℝ) (S N : 𝕄) (h' : ℝ) (S' N' : 𝕄) :
    selfLSSource b v h S N h' S' N' t =
      selfLUAct b (selfLVColumn 1 0 t h S N h' S' N') +
      selfLUAct v (selfLVColumn 0 1 t h S N h' S' N') := by
  obtain ⟨hu, hm, hh, ha, hd⟩ := self_lv_vectors b v t
  obtain ⟨L, hl⟩ := self_lu_linear b
  obtain ⟨K, hk⟩ := self_lu_linear v
  have hD (c : ℝ) : c • selfPairD b v t =
      (c * selfLFD 1 0 t) • b + (c * selfLFD 0 1 t) • v := by
    rw [hd, smul_add, smul_smul, smul_smul]
  have hd' := self_lv_rows b v h' S' N' 0 0
    (2 * selfLFD 1 0 t) (-2 * selfLCNu t * selfLFD 1 0 t) 0 0
    (2 * selfLFD 0 1 t) (-2 * selfLCNu t * selfLFD 0 1 t) (selfLCNu t)
  simp only [zero_smul, add_zero] at hd'
  dsimp only [selfLSSource, selfLVColumn]
  rw [hu, hm, hh, ha, hD, hD, self_lv_rows, hd']
  simp only [← hl, ← hk, map_add, map_smul, smul_add]
  abel

end HarmonicMap
