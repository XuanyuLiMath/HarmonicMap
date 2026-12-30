module

public import HarmonicMap.Defs.SelfEvenCore

/-!
# Matrix sums for the scalar and skew projections

III.3C.4, `main.tex` lines 12764–12813. Each sum involves the
first six target components. The seventh has zero skew row.
-/

open Finset

@[expose] public section

namespace HarmonicMap

/-- The commutator after removing the scalar multiplier and the common factor. -/
noncomputable def selfEvenComm (δ : Fin 6 → ℝ) (F : Fin 7 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, (δ i - δ j) ^ 2 *
    (∑ k, (F i.castSucc i k * F j.castSucc j k - F i.castSucc j k * F j.castSucc i k))

/-- Trace of the skew matrix against the quadratic inputs in the chosen output row. -/
noncomputable def selfEvenTraceRow (δ : Fin 6 → ℝ) (F : Fin 7 → Fin 6 → Fin 6 → ℝ)
    (i : Fin 6) : ℝ :=
  ∑ j : Fin 6, (δ i - δ j) * F j.castSucc i j

end HarmonicMap
