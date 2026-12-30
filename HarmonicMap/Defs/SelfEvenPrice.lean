module

public import HarmonicMap.Defs.SelfEvenForm

/-!
# Scalar terms in the reflection-even comparison

III.3C.4, `main.tex` lines 12620–12714. Symmetrize the two source
indices in (3C.2). The trace square is kept outside the entry sum.
-/

open Finset

@[expose] public section

namespace HarmonicMap

/-- Coefficient of a squared matrix entry before the trace-square correction. -/
noncomputable def selfEvenPrice (x c W : Fin 7 → ℝ) (K S : ℝ) (i j : Fin 7) : ℝ :=
  9.8563 + (if i = j then 12.293 else 14.295) * ((x i + x j) / 2) -
    4 / 11 * ((c i + c j) / 2) -
    (2 / 143 * S + (16 / 143 - 8 / 121) * ((W i ^ 2 + W j ^ 2) / 2) +
      (8 / 143 - 8 / 121) * W i * W j) / K

/-- Scalar projection and base contributions of a single symmetric input matrix. -/
noncomputable def selfEvenScalar (x c W : Fin 7 → ℝ) (K S : ℝ)
    (T : Fin 7 → Fin 7 → ℝ) : ℝ :=
  (∑ i, ∑ j, selfEvenPrice x c W K S i j * T i j ^ 2) -
    (4 / 143 - 2 / 63 + 16 / 847) * (∑ i, W i * T i i) ^ 2 / K

end HarmonicMap
