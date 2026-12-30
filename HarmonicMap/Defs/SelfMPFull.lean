module

public import HarmonicMap.Defs.SelfMP

/-!
# The three radial sources and their final bounds

III.6B.4 of `main.tex`. Each matrix sum includes both entries of
every off-diagonal pair, as required for the Frobenius norm.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The three source integrals in (FL2) acting on the centered profiles. -/
noncomputable def selfMPLinear (ν : Measure ℝ) (F : ℝ → ℝ) (G J : ℝ → 𝕄)
    (h : ℝ → ℝ) (S N : ℝ → 𝕄) : ℝ :=
  (∫ z, F z * h z ∂ν) + (∫ z, (G z * (S z)ᵀ).trace ∂ν) + (∫ z, (J z * (N z)ᵀ).trace ∂ν)

/-- The sum in (FL3) for the fixed comparison. -/
noncomputable def selfMPFull (ν : Measure ℝ) (X V t h₀ : ℝ) (S₀ : 𝕄)
    (d : Fin 6 → ℝ) (F : ℝ → ℝ) (G J : ℝ → 𝕄) : ℝ :=
  selfMPResult ν 0.87 X t (1 - h₀) ((∑ i, d i) / Real.sqrt 6) F +
    (∑ i, ∑ j, selfMPResult ν 0.885 V t (S₀ i j) (selfMOCubic d i j) (fun z => G z i j)) +
    (∑ i, ∑ j, selfMPResult ν 0.90 18.5 t 0 0 (fun z => J z i j))

end HarmonicMap
