module

public import HarmonicMap.Defs.SelfMJ
public import HarmonicMap.Defs.SelfMFBalance

/-!
# Grouping the radial terms in (FI5)–(FI7)

III.6B.4 and III.7C.1 of `main.tex`. Keep the shift and its linear
part separate from the three uniform potential bounds.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The price in (EV1) with weight 1.5. The factor g/(4C) is external. -/
noncomputable def selfMJMean (ρ : Measure ℝ)
    (h : ℝ → ℝ) (S N : ℝ → 𝕄) (h' : ℝ → ℝ) (S' N' : ℝ → 𝕄) : ℝ :=
  let w := (1.5 : ℝ)
  let wR := w / (w - 1)
  let wN := 5 * wR / (5 * wR - 3)
  w * selfLZBound ρ selfLGTrace 1 h h' +
    wR * selfLZBound ρ selfLGSym 0.2 (fun t => ‖S t‖) (fun t => ‖S' t‖) +
    wN * selfLZBound ρ selfLGSkew 0.12 (fun t => ‖N t‖) (fun t => ‖N' t‖)

/-- The remaining three quadratic forms with H below the trace function of (FI7). -/
noncomputable def selfMJRemainder (ρ : Measure ℝ) (p l R β u g δ c C H : ℝ)
    (h : ℝ → ℝ) (S N : ℝ → 𝕄) (h' : ℝ → ℝ) (S' N' : ℝ → 𝕄) : ℝ :=
  let ν := g / (4 * C)
  let ξ := g / (4 * selfLQY p g δ c)
  let ζ := g / (4 * selfLQZ p g δ c)
  let Y := selfLQMuY p g δ c
  let Z := selfLQMuZ p g δ c
  let B := selfLQMuN p g δ c
  let m := 19.3158 - 8.216 * p ^ 2 - 28.08 * l - 14 * R - u - (37 - 10 * p) * l -
    44.5 * g * Y + H
  let s := 4 - 4 * β - u - g * (17 * Y + 24 * Z) + selfMIMin p ν ξ ζ
  let n := 25.7 - u - 645 * ν - (17800 / 7) * ζ - (460 / 7) * g * B
  selfMJRow ρ 0.87 m h h' +
    selfMJRow ρ 0.885 s (fun t => ‖S t‖) (fun t => ‖S' t‖) +
    selfMJRow ρ 0.90 n (fun t => ‖N t‖) (fun t => ‖N' t‖)

end HarmonicMap
