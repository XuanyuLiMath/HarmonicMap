module

public import HarmonicMap.Defs.SelfOCFive
public import HarmonicMap.Defs.SelfWJ

/-!
# The odd zero-to-one pairing

III.5E.2 of `main.tex`. The first column acts along b
and the second acts along v.
-/

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The first component of M in (LI). -/
noncomputable def selfOCFiveMB (r : ℝ) : ℝ :=
  51.8925 * r - 4.7175 * r ^ 3

/-- The second component of M in (LI). -/
noncomputable def selfOCFiveMV (r : ℝ) : ℝ :=
  -298.03125 * r + 27.09375 * r ^ 3

/-- The first component of G after the derivative shift. -/
noncomputable def selfOCFiveGB (t : ℝ) : ℝ :=
  1 + 94.5 * t ^ 2 + 66 * (t ^ 2) ^ 2

/-- The second component of G after the derivative shift. -/
noncomputable def selfOCFiveGV (t : ℝ) : ℝ :=
  -8 + 144 * t ^ 2

/-- First symmetric numerator in (OC5). -/
noncomputable def selfOCFiveSB (t r : ℝ) (O E : 𝕄) : 𝕄 :=
  selfOCFiveS t (selfWJCoeffB r + selfOCFiveMB r) (selfOCFiveGB t) (13 + 6 * t ^ 2) O E

/-- Second symmetric numerator in (OC5). -/
noncomputable def selfOCFiveSV (t r : ℝ) (O E : 𝕄) : 𝕄 :=
  selfOCFiveS t (selfWJCoeffV r + selfOCFiveMV r) (selfOCFiveGV t) 16 O E

/-- First skew numerator in (OC5). -/
noncomputable def selfOCFiveNB (t r : ℝ) (O E : 𝕄) : 𝕄 :=
  selfOCFiveN t (selfWJCoeffB r + selfOCFiveMB r) (selfOCFiveMB r)
    (selfOCFiveGB t) (13 + 6 * t ^ 2) O E

/-- Second skew numerator in (OC5). -/
noncomputable def selfOCFiveNV (t r : ℝ) (O E : 𝕄) : 𝕄 :=
  selfOCFiveN t (selfWJCoeffV r + selfOCFiveMV r) (selfOCFiveMV r)
    (selfOCFiveGV t) 16 O E

end HarmonicMap
