module

public import HarmonicMap.Defs.SelfLC

/-!
# Six rows of the varying quadratic source

III.6A.5 of `main.tex`, table (6A.3). The row sum takes arbitrary
vectors H and A to display both placements of the derivative.
-/

open MeasureTheory Matrix

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- A in the varying symmetric source with derivative on the linear profile. -/
noncomputable def selfLDA (b v : 𝔽) (t : ℝ) : 𝔽 :=
  selfLCNu t • ((6 : ℝ) • selfPairDOne b v t + selfPairP b v t) -
    (2 * t * selfLCNuT t) • selfPairD b v t

/-- The dual coefficient, with derivative on the quadratic profile. -/
noncomputable def selfLDADual (b v : 𝔽) (t : ℝ) : 𝔽 :=
  selfLCNu t • ((12 : ℝ) • selfPairDOne b v t - selfPairP b v t)

/-- The six pairings hY, RY, RA, RN, NY and NN in table (6A.3). -/
noncomputable def selfLDRows (h : ℝ) (S N : 𝕄) (U M H A : 𝔽) (c : ℝ) (y : 𝓑) : ℝ :=
  h * (Real.sqrt 5 / 6 * selfLBY (U + H) y) +
    selfLBY (toEuclideanLin S ((1 + c) • U + (12 : ℝ) • M + (7 : ℝ) • H + A)) y /
      Real.sqrt 120 +
    selfLBA S (U - H + (c / 45) • (U + (20 : ℝ) • M) + (1 / 5 : ℝ) • A) y +
    selfLBB S (U - (3 : ℝ) • M + (2 : ℝ) • H - (c / 9) • (U + (5 : ℝ) • M) -
      (2 / 3 : ℝ) • A) y -
    selfLBY (toEuclideanLin N (U + (4 : ℝ) • M + (5 : ℝ) • H)) y / Real.sqrt 30 +
    selfLBB N (U - M) y

/-- The D column of the table. The common height factor is outside this definition. -/
noncomputable def selfLDDeriv (b v : 𝔽) (h : ℝ) (S N : 𝕄) (t : ℝ) (y : 𝓑) : ℝ :=
  let D := selfPairD b v t
  selfLDRows h S N 0 0 ((2 : ℝ) • D) ((-2 * selfLCNu t) • D) (selfLCNu t) y

/-- The source with the derivative on the three variable matrix coefficients. -/
noncomputable def selfLDSource (b v : 𝔽) (h : ℝ) (S N : 𝕄)
    (h' : ℝ) (S' N' : 𝕄) (t : ℝ) (y : 𝓑) : ℝ :=
  selfLDRows h S N (selfLAU b v t) (selfLAM b v t) (selfLAH b v t) (selfLDA b v t)
    (selfLCNu t) y + t * selfLDDeriv b v h' S' N' t y

/-- The adjoint placement, with the derivative on the quadratic. -/
noncomputable def selfLDDual (b v : 𝔽) (h : ℝ) (S N : 𝕄) (t : ℝ) (y Y : 𝓑) : ℝ :=
  selfLDRows h S N (selfLAU b v t) (selfLAM b v t) (selfLAHDual b v t) (selfLDADual b v t)
    (selfLCNu t) y - t * selfLDDeriv b v h S N t Y

end HarmonicMap
