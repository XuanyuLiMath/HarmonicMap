module

public import HarmonicMap.Defs.SelfMS
public import HarmonicMap.SixSphere.SelfMRMean
public import HarmonicMap.SixSphere.SelfMRRows
public import HarmonicMap.SixSphere.SelfLSLine
import Mathlib.Tactic.Ring

/-!
# Linearity of the three signed radial terms

III.6B.4 of `main.tex`. Each fixed test acts linearly on the trace and two
matrix entries, including the shift of the mass term.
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

private theorem ms_low_linear (b v P Q : 𝔽) (t : ℝ) (x y : 𝓦) (s : ℝ) :
    selfMSLow b v P Q t (x + s • y) =
      selfMSLow b v P Q t x + s * selfMSLow b v P Q t y := by
  obtain ⟨L, hL⟩ := self_mr_mean (selfLAU b v t) (selfLAM b v t) (selfLAGDual b v t) P
  obtain ⟨M, hM⟩ := self_mr_mean 0 0 (selfPairD b v t) Q
  let B := fun w : 𝓦 => ((1 - 0.16) * w.1, w.2.1, w.2.2)
  have h (w : 𝓦) : selfMSLow b v P Q t w = L (B w) + 2 * t * M (B w) := by
    unfold B selfMSLow selfLAZeroHigh
    rw [hL, hM]
  have hs : B (x + s • y) = B x + s • B y := by
    apply Prod.ext
    · change (1 - 0.16) * (x.1 + s * y.1) = (1 - 0.16) * x.1 + s * ((1 - 0.16) * y.1)
      ring
    · rfl
  rw [h, h, h, hs, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private theorem ms_pair_map (L : 𝓦 →L[ℝ] 𝓢) (P : 𝓢) (x y : 𝓦) (s : ℝ) :
    selfLSPair (L (x + s • y)) P = selfLSPair (L x) P + s * selfLSPair (L y) P := by
  have h : L (x + s • y) = L x + s • L y :=
    (L.map_add _ _).trans (congrArg (L x + ·) (L.map_smul s y))
  exact (congrArg (fun z => selfLSPair z P) h).trans (self_ls_pair (L x) (L y) P s)

private theorem ms_pair_linear (L M : 𝓦 →L[ℝ] 𝓢) (P Q : 𝓢) (t : ℝ) (x y : 𝓦) (s : ℝ) :
    selfLSPair (L (x + s • y)) P - t * selfLSPair (M (x + s • y)) Q =
      selfLSPair (L x) P - t * selfLSPair (M x) Q +
        s * (selfLSPair (L y) P - t * selfLSPair (M y) Q) := by
  rw [ms_pair_map L, ms_pair_map M]
  ring

private theorem ms_high_linear (b v : 𝔽) (P Q : 𝓢) (t : ℝ) (x y : 𝓦) (s : ℝ) :
    selfMSHigh b v P Q t (x + s • y) =
      selfMSHigh b v P Q t x + s * selfMSHigh b v P Q t y := by
  obtain ⟨L, hL⟩ := self_mr_rows (selfLAU b v t) (selfLAM b v t) (selfLAHDual b v t)
    (selfLDADual b v t) (selfLCNu t)
  obtain ⟨M, hM⟩ := self_mr_rows 0 0 (selfMSHighD b v t).1 (selfMSHighD b v t).2 (selfLCNu t)
  have h (w : 𝓦) : selfMSHigh b v P Q t w = selfLSPair (L w) P - t * selfLSPair (M w) Q := by
    rcases w with ⟨a, S, N⟩
    rw [hL, hM]
    rfl
  rw [h, h, h]
  exact ms_pair_linear L M P Q t x y s

private theorem ms_shift_linear (h₀ u : ℝ) (S₀ : 𝕄) (x y : 𝓦) (s : ℝ) :
    selfMJLinear h₀ u (x + s • y).1 S₀ (x + s • y).2.1 =
      selfMJLinear h₀ u x.1 S₀ x.2.1 + s * selfMJLinear h₀ u y.1 S₀ y.2.1 := by
  simp only [selfMJLinear, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have h (i j) : S₀ i j * (s * y.2.1 i j) = s * (S₀ i j * y.2.1 i j) := by ring
  simp only [h, ← Finset.mul_sum]
  ring

/-- Every pointwise instance of (FL2) is a linear functional of the three profiles. -/
theorem self_ms_linear (ν : Measure ℝ) (p g δ c h₀ u : ℝ)
    (b v m : 𝔽) (S₀ : 𝕄) (t : ℝ) (x y : 𝓦) (s : ℝ) :
    let F := selfMSForm ν p g δ c h₀ u b v m S₀
    F t (x + s • y) = F t x + s * F t y := by
  dsimp only [selfMSForm]
  rw [ms_low_linear, ms_high_linear, ms_shift_linear]
  ring

end HarmonicMap
