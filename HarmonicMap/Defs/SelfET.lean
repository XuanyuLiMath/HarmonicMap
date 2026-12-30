module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.Defs.SelfAKFrame
public import HarmonicMap.Defs.SelfWRSix

/-!
# The three even first-mode potentials

III.5H.1 of `main.tex`. The argument r is the radius, R the
weak budget and β the ratio b₀/B_* in (ET).
-/

open Matrix
open scoped Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The potential on the centered trace. -/
noncomputable def selfETTrace (p l R r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  let Q := 1 + 7.90 * p ^ 2 + 27 * l
  20.3558 + 0.684 * (1 - p ^ 2) * r - (37 - 10 * p) * l -
    1.04 * Q - 14 * R * r ^ 2 / selfWRSixW x +
    x * (42.7562 / (1 + r) - 28.20 + 9.8865 * r)

/-- The potential on the trace-free symmetric deviation. -/
noncomputable def selfETSym (p β r : ℝ) : ℝ :=
  let s := r ^ 2
  let q := max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2)
  17.67 + 37.27 * s + 2.72 * s * (1 - s) - (29.795 + q) * r - 9.887 * r ^ 3 +
    4 * (1 - β)

/-- The potential on the skew component. -/
noncomputable def selfETSkew (p r : ℝ) : ℝ :=
  let s := r ^ 2
  let x := 1 - s
  38.98 + 43.33 * s + 3.58 * s * x -
    (29.795 + 8.24 * p + 0.684 * p ^ 2) * r - 9.887 * r ^ 3 - 2.92 * x

/-- The integrand of (ET), with the full shifted mass in the last term.
D is the signed derivative matrix of the even mode O. -/
noncomputable def selfETForm (O D S₀ : 𝕄) (h₀ p l R β u r : ℝ) : ℝ :=
  let H := selfAKTrace O - h₀
  let T := selfAKSym O - S₀
  let N := selfAKSkew O
  let V := (6.3536 + 1.14 * r ^ 2) *
    (‖selfAKSym D‖ ^ 2 + ‖selfAKSkew D‖ ^ 2 + selfAKTrace D ^ 2)
  V - (50.2 + 13.5 * r ^ 2) * (‖T‖ ^ 2 + ‖N‖ ^ 2 + H ^ 2) +
    selfETTrace p l R r * H ^ 2 + selfETSym p β r * ‖T‖ ^ 2 + selfETSkew p r * ‖N‖ ^ 2 -
    u * ((-h₀ + -H) ^ 2 + ‖S₀ + T‖ ^ 2 + ‖N‖ ^ 2)

end HarmonicMap
