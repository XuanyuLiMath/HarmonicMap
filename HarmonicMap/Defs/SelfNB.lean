module

public import HarmonicMap.Defs.SelfMZ
public import HarmonicMap.Defs.SelfLT

/-!
# Vector form of the fixed inverse cost

III.7B.3 of `main.tex`. The three vector profiles appear before
the angular maps. The signed lowering input includes S d.
-/

open MeasureTheory Matrix

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The vector input y + S d. -/
noncomputable def selfNBLine (b v : 𝔽) (h : ℝ) (S : 𝕄) (t : ℝ) : 𝔽 :=
  selfLCVector b v h t + toEuclideanLin S (selfLCLower b v t)

/-- The contraction estimate (EV8) applied once per angular column. -/
noncomputable def selfNBVector (ν : Measure ℝ) (p q δ c : ℝ) (b v : 𝔽)
    (h : ℝ) (S : 𝕄) : ℝ :=
  selfLRFixed ν (selfLPA 38.8 9.9 p q δ c) (selfLPP (-3.88) 2.664 p q δ)
      (selfLPE 83 21.6 p q δ c) (selfLPD 63 23.7 p q δ c) 2 (selfNBLine b v h S) +
    0.00326 * p ^ 2 * selfLRFixed ν (selfLPA 41.1 7.06 p q δ c) (selfLPP (-6.99) 2.255 p q δ)
      (selfLPE 78 17.99 p q δ c) (selfLPD 49 18.8 p q δ c) 2 (selfLCRaise b v) +
    0.000724 * p ^ 2 * selfLRFixed ν (selfLPA 58 7.06 p q δ c) (selfLPP (-9.08) 2.255 p q δ)
      (selfLPE 90 17.99 p q δ c) (selfLPD 55 18.8 p q δ c) 8 (selfLCTangent b v)

end HarmonicMap
