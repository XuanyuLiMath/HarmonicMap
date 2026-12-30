module

public import HarmonicMap.Defs.SelfMP

/-!
# The two remaining inverse forms

III.7D of `main.tex`. The third and fifth coefficients of
the shifted source enter through the same Schur complement.
Write the constant corrections separately.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Third coefficient of the constant function. -/
noncomputable def selfNYThree : ℝ :=
  (75 * Real.pi / 256) / (72 * Real.sqrt (32 / 2079))

/-- The fifth denominator in (FL3). -/
noncomputable def selfNYD (η Z t : ℝ) : ℝ :=
  Z + 7.12 * t + η * selfMGC ^ 2 / selfMGD

/-- The coefficient multiplying degree five in the first square. -/
noncomputable def selfNYK (η Z t : ℝ) : ℝ :=
  η * selfMGC / selfNYD η Z t

/-- The first denominator after elimination. -/
noncomputable def selfNYQ (η Z t : ℝ) : ℝ :=
  Z + η * selfMGD - η * selfMGC * selfNYK η Z t

/-- The positive coefficient on the squared constant shift. -/
noncomputable def selfNYGain (ν : Measure ℝ) (t : ℝ) : ℝ :=
  t * (18.8 * selfMPFive ^ 2 + 50.4 * selfMOTail ν (fun _ => 1))

/-- The lower bound for the symmetric potential plus the diagonal kinetic contribution. -/
noncomputable def selfNYZ (t : ℝ) : ℝ := (4.56 + 0.70 * t) * t

/-- The combination of the two low symmetric modes in (FI24). -/
noncomputable def selfNYFirst (t u : ℝ) (R₃ R₅ S C : 𝕄) : 𝕄 :=
  R₃ + t • C - (2 * u * selfNYThree) • S +
    selfNYK 0.885 (selfNYZ t) t • (R₅ + (selfMPFive * (37.6 * t - 2 * u)) • S)

/-- The two remaining costs, including the positive term, in (FI23). -/
noncomputable def selfNYPrice (p g t : ℝ) : ℝ :=
  ((1.094 + 0.117 * p) * g + 0.148 * p * t) ^ 2 / (4 * (47.25 + 11.68 * t + 0.70 * t ^ 2)) +
    (0.393 * g + 0.191 * p * t) ^ 2 / (4 * (43.28 * t)) - 0.000455 * p ^ 2 * t

/-- The third mode of the full trace source including its cubic term. -/
noncomputable def selfNYHThree (x t h u c : ℝ) : ℝ :=
  x + 2 * u * h * selfNYThree + t * c

/-- The fifth mode of the full trace source with both constant corrections. -/
noncomputable def selfNYHFive (y t h u : ℝ) : ℝ :=
  y + (37.6 * t * (1 - h) + 2 * u * h) * selfMPFive

/-- Price of the trace row in (FI21), with both low squares retained. -/
noncomputable def selfNYTraceCost (Z t g J Y : ℝ) : ℝ :=
  J ^ 2 / (4 * selfNYQ 0.87 Z t) + Y ^ 2 / (4 * selfNYD 0.87 Z t) +
    (1.448 * t + 0.187 * g) ^ 2 / (4 * (Z + 38.72 * t)) - 0.0253 * t

end HarmonicMap
