module

public import HarmonicMap.Defs.SelfMC

/-!
# Costs of the varying part in (EV7)

III.6B.3 of `main.tex`. The two terms have different
weights. The symmetric profile occurs in both the
second and the third rows.
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The four full norm estimates, with inverse costs y, z, n. -/
noncomputable def selfMDFull (ν : Measure ℝ) (w y z n : ℝ)
    (h : ℝ → ℝ) (S N : ℝ → 𝕄) (h' : ℝ → ℝ) (S' N' : ℝ → 𝕄) : ℝ :=
  let u := w / (w - 1)
  let v := 5 * u / (5 * u - 3)
  w * y * selfLZBound ν selfLYTrace 0.20 h h' +
    u * y * selfLZBound ν selfLYLower 0.49 (fun t => ‖S t‖) (fun t => ‖S' t‖) +
    z * selfLZBound ν selfLYUpper 0.63 (fun t => ‖S t‖) (fun t => ‖S' t‖) +
    v * n * selfLZBound ν selfLYSkew 0.60 (fun t => ‖N t‖) (fun t => ‖N' t‖)

/-- The four estimates for the projection onto constants, with weights y, z, n. -/
noncomputable def selfMDMean (ν : Measure ℝ) (w y z n : ℝ)
    (h : ℝ → ℝ) (S N : ℝ → 𝕄) : ℝ :=
  let u := w / (w - 1)
  let v := 5 * u / (5 * u - 3)
  w * y * (89 * ∫ t, h t ^ 2 ∂ν) + u * y * (34 * ∫ t, ‖S t‖ ^ 2 ∂ν) +
    z * (96 * ∫ t, ‖S t‖ ^ 2 ∂ν) + v * n * (184 * ∫ t, ‖N t‖ ^ 2 ∂ν)

end HarmonicMap
