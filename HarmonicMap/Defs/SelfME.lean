module

public import HarmonicMap.Defs.SelfLF

/-!
# Pairing with the low part of the angular mean

III.6B.4 of `main.tex`. Each of the three columns in the
pairing may be reduced by its own fraction. No division
by the size of the two input vectors is needed.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Action of the three columns with separate scalar factors. -/
noncomputable def selfMEAct (x y z h : ℝ) (S N : 𝕄) (b : 𝔽) : 𝔽 :=
  selfLEAct (x * h) (y • S) (z • N) b

/-- The two columns paired with the low angular mean. -/
noncomputable def selfMEPair (b v F : 𝔽) (x y z h k : ℝ) (S N T R : 𝕄) : ℝ :=
  ⟪selfMEAct x y z h S N b + selfMEAct x y z k T R v, F⟫

/-- The factor multiplying the squared low norm in (6B.6). -/
noncomputable def selfMEFactor (w C x y z : ℝ) : ℝ :=
  let u := w / (w - 1)
  let v := 5 * u / (5 * u - 3)
  C * (x ^ 2 / w + y ^ 2 / u + z ^ 2 / v)

/-- The signed pairing after independent rescaling of the three profiles. -/
noncomputable def selfMEForm (b v F : 𝔽) (t x y z h : ℝ) (S N : 𝕄)
    (h' : ℝ) (S' N' : 𝕄) : ℝ :=
  selfLFForm b v F t (x * h) (y • S) (z • N) (x * h') (y • S') (z • N')

end HarmonicMap
