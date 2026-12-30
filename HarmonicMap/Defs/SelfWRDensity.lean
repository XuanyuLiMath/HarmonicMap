module

public import HarmonicMap.Defs.SelfWRWeight
public import Mathlib.Analysis.Real.Sqrt

/-!
# The radial terms in the comparison

III.4A.1–3, `main.tex` lines 13618–13679 and 13818–13837.
The second argument of the kinetic form is the derivative
multiplied by one minus squared height.
-/

@[expose] public section

namespace HarmonicMap

/-- The constant term V₇ in (W7). -/
noncomputable def selfWRSeven : ℝ :=
  1.69 * (13.5 + 6 * (5 - 2.25 * 0.68 / (1 + 0.10 / 4)) / 1.1)

/-- The potential appearing in the original weak comparison. -/
noncomputable def selfWRPotential (t : ℝ) : ℝ :=
  let x := t ^ 2
  let s := 1 - x
  let c : ℝ := 1.69 ^ 2 / 11
  let κ := 1 + 0.10 * x
  let J := s * (5.25 * κ ^ 2 - 4 * 0.10 * x * κ + 4 * 0.10 ^ 2 * x * s)
  let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - c) + 1.14 * (1 - 7 * x)
  (-5) * A - 6.25 * c - Real.sqrt s * (39.6812 - 9.8865 * x) +
    5 * J - 21 * κ ^ 2 + 22.5 * 0.68 * κ

/-- Kinetic coefficient applied to the weighted derivative, plus potential. -/
noncomputable def selfWRForm (t d y : ℝ) : ℝ :=
  (selfWRBc + 1.14 * (1 - t ^ 2)) * d ^ 2 + selfWRSigma * (d ^ 2 / (1 - t ^ 2)) +
    selfWRPotential t * y ^ 2

/-- The full radial integrand after the even and odd parts are recombined. -/
noncomputable def selfWRDensity (α t d y : ℝ) : ℝ :=
  selfWRForm t d y - 2 * α * Real.sqrt (1 - t ^ 2) * t * selfWRU (t ^ 2) * y

/-- Linear-mode coefficient after applying (4A.1). -/
noncomputable def selfWRLinear (t : ℝ) : ℝ :=
  let s := 1 - t ^ 2
  selfWRBc * s ^ 2 + 1.14 * s ^ 3 + selfWRSigma * s +
    (-89.74 + 42.45 * t ^ 2) * t ^ 2 -
      2 * Real.sqrt s * t ^ 2 * selfWRU (t ^ 2)

/-- Coefficient to integrate by parts in the linear cross term. -/
noncomputable def selfWRFlux (t : ℝ) : ℝ :=
  let s := 1 - t ^ 2
  selfWRBc * s + 1.14 * s ^ 2 + selfWRSigma

end HarmonicMap
