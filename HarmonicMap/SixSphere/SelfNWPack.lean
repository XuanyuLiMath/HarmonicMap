module

public import HarmonicMap.Defs.SelfNW
public import HarmonicMap.SixSphere.SelfNTGroup
public import HarmonicMap.SixSphere.SelfNTUnits

/-!
# Reading the signed coefficients on matrix units

III.7B.7–8 of `main.tex`. At degrees three and
five use the same witnesses on all entries of the two matrices.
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

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- Regroup the two rows with the same signed coefficients on every test matrix. -/
theorem self_nw_pack {B : 𝓡 → 𝓒 → 𝓡 → ℝ → 𝓒 → Prop} (S : 𝕄) (b v : 𝔽)
    {x : 𝓡} {y : ℝ} {R U A C N V D : 𝓒}
    (h : B (selfNRA x R) (selfNRF U A C) (selfNRW A C) (selfNRSkew y N) (selfNRSkewF V D)) :
    selfNWRow B S b v (selfNTRead selfNTUnitR (selfNTR S b v x R U A C))
      (selfNTRead selfNTUnitN (selfNTN S b v y N V D)) := by
  refine ⟨_, _, _, _, _, h, ?_, ?_⟩
  · ext i j
    exact self_nt_group_r S b v x R U A C _ (self_nt_shape i j).1
  · ext i j
    exact self_nt_group_n S b v y N V D _ (self_nt_shape i j).2.2

end HarmonicMap
