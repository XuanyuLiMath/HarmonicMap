module

public import HarmonicMap.Defs.SelfMQ
public import HarmonicMap.Defs.SelfMR
public import HarmonicMap.Defs.SelfMJ

/-!
# The three signed terms of the radial source

III.6B.4 of `main.tex`. Place the derivative on the low quadratic
and the fixed shift, then add the two mean corrections.
-/

open MeasureTheory Matrix

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- Weighted derivative of the common vector coefficient D. -/
noncomputable def selfMSDT (b : 𝔽) (t : ℝ) : 𝔽 :=
  (12 * t * (1 - t ^ 2)) • b

/-- The derivative coefficient on the low mean. -/
noncomputable def selfMSLowD (b v : 𝔽) (t : ℝ) : 𝔽 :=
  (-2 : ℝ) • selfPairD b v t

/-- The two derivative coefficients on the quadratic. -/
noncomputable def selfMSHighD (b v : 𝔽) (t : ℝ) : 𝔽 × 𝔽 :=
  ((2 : ℝ) • selfPairD b v t, (-2 * selfLCNu t) • selfPairD b v t)

/-- Their two weighted derivatives. -/
noncomputable def selfMSHighT (b v : 𝔽) (t : ℝ) : 𝔽 × 𝔽 :=
  ((2 : ℝ) • selfMSDT b t,
    (-2 * selfLCNu t) • selfMSDT b t + (-2 * selfLCNuT t) • selfPairD b v t)

/-- The remaining low mean term after using the fraction .16 in (6B.6). -/
noncomputable def selfMSLow (b v F Y : 𝔽) (t : ℝ) (w : 𝓦) : ℝ :=
  selfLAZeroHigh b v F Y t ((1 - 0.16) * w.1) w.2.1 w.2.2

/-- The varying source acting on the minimizing shift and its weighted derivative. -/
noncomputable def selfMSHigh (b v : 𝔽) (X Y : 𝓢) (t : ℝ) (w : 𝓦) : ℝ :=
  let L := selfLSRows w.1 w.2.1 w.2.2
  let c := selfLCNu t
  let d := selfMSHighD b v t
  selfLSPair (L (selfLAU b v t) (selfLAM b v t) (selfLAHDual b v t)
    (selfLDADual b v t) c) X - t * selfLSPair (L 0 0 d.1 d.2 c) Y

/-- Source functional before orthogonal projection to the three matrix summands. -/
noncomputable def selfMSForm (ν : Measure ℝ) (p g δ c h₀ u : ℝ)
    (b v m : 𝔽) (S₀ : 𝕄) (t : ℝ) (w : 𝓦) : ℝ :=
  let P := m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let Q := (21 / 4 * t * (1 - t ^ 2)) • b
  let U := selfLSFixed b v h₀ S₀
  let X := selfLTStar ν p g δ c U t
  let Y := selfMQStar ν p g δ c U t
  selfMSLow b v P Q t w + selfMSHigh b v X Y t w + selfMJLinear h₀ u w.1 S₀ w.2.1

end HarmonicMap
