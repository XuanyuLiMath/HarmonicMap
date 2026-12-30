module

public import HarmonicMap.Defs.SelfNJ
public import HarmonicMap.SixSphere.SelfMYZonal
public import HarmonicMap.SixSphere.SelfNHZonal
import Mathlib.Tactic.Ring

/-!
# The three columns for a fixed pair

III.7B.5 of `main.tex`. Both terms of the dual formula contribute
to each of the two nonconstant polynomials.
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

/-- The integrand of the signed product before integration against an odd mode. -/
theorem self_nj_weights (p : ℝ × ℝ) (x : 𝓡) (t : ℝ) :
    p.1 * selfNGValue x t - t * p.2 * selfNGDeriv x t =
      selfNJDot (selfNJWeights p t) x := by
  unfold selfNGValue selfNGDeriv
  rw [(self_my_zonal t).1, (self_my_zonal t).2, (self_nh_zonal t).1, (self_nh_zonal t).2]
  dsimp only [selfNJDot, selfNJWeights]
  ring

end HarmonicMap
