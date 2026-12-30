module

public import HarmonicMap.Defs.SelfMO

/-!
# The projected source and the completed radial price

III.6B.4 and III.7C.2 of `main.tex`. The inner product on the
tail is given by subtracting the three normalized projections.
The two by two matrix is evaluated by eliminating degree five.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- Bilinear form of the tail after removing degrees one, three and five. -/
noncomputable def selfMPPair (ν : Measure ℝ) (F W : ℝ → ℝ) : ℝ :=
  (∫ z, F z * W z ∂ν) - (∫ z, selfMOOne z * F z ∂ν) * (∫ z, selfMOOne z * W z ∂ν) -
    (∫ z, selfMGThree z * F z ∂ν) * (∫ z, selfMGThree z * W z ∂ν) -
    (∫ z, selfMGFive z * F z ∂ν) * (∫ z, selfMGFive z * W z ∂ν)

/-- The contribution from the two retained modes in (FL3), including the fixed shift. -/
noncomputable def selfMPModes (η Z t r a b : ℝ) : ℝ :=
  let D := Z + 7.12 * t + η * selfMGC ^ 2 / selfMGD
  let k := η * selfMGC / D
  let Q := Z + η * selfMGD - η * selfMGC * k
  18.8 * t * r ^ 2 - ((a + k * b) ^ 2 / Q + b ^ 2 / D) / 4

/-- The fifth coefficient of the constant function. -/
noncomputable def selfMPFive : ℝ :=
  9 * (75 * Real.pi / 256) / (11440 * Real.sqrt (32 / 2079 * (216 / 5577)))

/-- Lower bound in (FL3) for one scalar coordinate. -/
noncomputable def selfMPResult (ν : Measure ℝ) (η Z t d c : ℝ) (F : ℝ → ℝ) : ℝ :=
  let r := selfMPFive * d
  let a := (∫ z, selfMGThree z * F z ∂ν) + t * c
  let b := (∫ z, selfMGFive z * F z ∂ν) + 37.6 * t * r
  let K := fun z => F z + 100.8 * t * d
  selfMPModes η Z t r a b + 50.4 * t * selfMOTail ν (fun _ => 1) * d ^ 2 -
    selfMOTail ν K / (4 * (Z + 38.72 * t))

end HarmonicMap
