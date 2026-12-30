module

public import HarmonicMap.SixSphere.SelfMSContinuous
public import HarmonicMap.SixSphere.SelfMQStar
public import HarmonicMap.SixSphere.SelfMRPair
public import HarmonicMap.SixSphere.SelfLSLine
public import HarmonicMap.SixSphere.SelfLAProductLinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-!
# Continuity of the actual radial source

III.6B.4 of `main.tex`. The fixed polynomial shift is continuous with its
weighted derivative, including at the two endpoints.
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

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

private theorem ms_rows_continuous (w : 𝓦) {U M H A : ℝ → 𝔽} {c : ℝ → ℝ}
    (hu : Continuous U) (hm : Continuous M) (hh : Continuous H) (ha : Continuous A)
    (hc : Continuous c) :
    Continuous (fun t => selfLSRows w.1 w.2.1 w.2.2 (U t) (M t) (H t) (A t) (c t)) := by
  obtain ⟨L, hl⟩ := self_ls_line
  obtain ⟨P, T, -, -, hp, ht, -⟩ := self_la_product_linear
  have hs := (toEuclideanLin w.2.1).continuous_of_finiteDimensional
  have hn := (toEuclideanLin w.2.2).continuous_of_finiteDimensional
  simp only [selfLSRows, ← hl, ← hp, ← ht]
  fun_prop

private theorem ms_low_continuous (b v : 𝔽) (w : 𝓦) {P Q : ℝ → 𝔽}
    (hp : Continuous P) (hq : Continuous Q) :
    Continuous (fun t => selfMSLow b v (P t) (Q t) t w) := by
  obtain ⟨cu, cm, -, -, cg, -⟩ := self_ms_continuous b v
  have hd : Continuous (selfPairD b v) := by unfold selfPairD; fun_prop
  have hs := (toEuclideanLin w.2.1).continuous_of_finiteDimensional
  have hn := (toEuclideanLin w.2.2).continuous_of_finiteDimensional
  unfold selfMSLow selfLAZeroHigh selfLAZeroRow
  fun_prop

private theorem ms_high_continuous (b v : 𝔽) (w : 𝓦) {P Q : ℝ → 𝓢}
    (hp : Continuous P) (hq : Continuous Q) :
    Continuous (fun t => selfMSHigh b v (P t) (Q t) t w) := by
  obtain ⟨cu, cm, cn, -, -, -, -, -, cg, cd, -⟩ := self_ms_continuous b v
  have hu : Continuous (fun _ : ℝ => (0 : 𝔽)) := continuous_const
  have hr := ms_rows_continuous w cu cm cg.fst cg.snd cn
  have he := ms_rows_continuous w hu hu cd.fst cd.snd cn
  apply continuousOn_univ.mp
  exact (self_mr_pair_continuous hr.continuousOn hp.continuousOn).sub
    (continuousOn_id.mul (self_mr_pair_continuous he.continuousOn hq.continuousOn))

/-- Continuity against each of the fixed coordinate tests for (FL2). -/
theorem self_ms_form (ν : Measure ℝ) (p g δ c h₀ u : ℝ) (b v m : 𝔽) (S₀ : 𝕄) (w : 𝓦) :
    Continuous (fun t => selfMSForm ν p g δ c h₀ u b v m S₀ t w) := by
  let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let Q := fun t : ℝ => (21 / 4 * t * (1 - t ^ 2)) • b
  have hp : Continuous P := by unfold P; fun_prop
  have hq : Continuous Q := by unfold Q; fun_prop
  obtain ⟨hx, hy, -⟩ := self_mq_star ν p g δ c (selfLSFixed b v h₀ S₀)
  exact ((ms_low_continuous b v w hp hq).add
    (ms_high_continuous b v w hx hy)).add continuous_const

end HarmonicMap
