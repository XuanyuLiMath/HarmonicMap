module

public import HarmonicMap.SixSphere.SelfMSSplit

/-!
# Separating the fixed angular rows

III.6B.4 of `main.tex`. Split the value and the derivative before pairing
with the polynomial shift.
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

/-- Put the two terms with variable coefficients next to the fixed row. -/
theorem self_ms_forward (w d : 𝓦) (U M H A f g : 𝔽) (c t : ℝ) (P : 𝓢) :
    let X := selfLSRows w.1 w.2.1 w.2.2 U M H A c
    let Y := selfLSRows d.1 d.2.1 d.2.2 0 0 f g c
    selfLSPair (X + t • Y) P =
      selfLSPair (selfLSRows w.1 w.2.1 w.2.2 U M 0 0 c) P +
        selfLSPair (selfLSRows w.1 w.2.1 w.2.2 0 0 H A c) P + t * selfLSPair Y P := by
  intro X Y
  refine (self_ls_pair X Y P t).trans ?_
  apply congrArg (· + t * selfLSPair Y P)
  exact (congrArg (fun z => selfLSPair z P) (self_ms_rows w.1 w.2.1 w.2.2 U M H A c)).trans
    (self_ms_pair _ _ _)

/-- The same splitting in the undifferentiated quadratic test. -/
theorem self_ms_backward (w : 𝓦) (U M H A : 𝔽) (c : ℝ) (P : 𝓢) :
    selfLSPair (selfLSRows w.1 w.2.1 w.2.2 U M H A c) P =
      selfLSPair (selfLSRows w.1 w.2.1 w.2.2 U M 0 0 c) P +
        selfLSPair (selfLSRows w.1 w.2.1 w.2.2 0 0 H A c) P :=
  (congrArg (fun z => selfLSPair z P) (self_ms_rows w.1 w.2.1 w.2.2 U M H A c)).trans
    (self_ms_pair _ _ _)

end HarmonicMap
