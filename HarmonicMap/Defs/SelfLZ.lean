module

public import HarmonicMap.Defs.SelfLY

/-!
# Scalar quantities in (6B.5)

III.6B.3 of `main.tex`. Use a common height function for
each pair, its two charges and the bound after summing
the two directions with the dual weights.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- A single radial pair acting on an entry W and its weighted derivative D. -/
noncomputable def selfLZEntry (i j k l m n d e : ℝ) (W D : ℝ → ℝ) (B V t : ℝ) : ℝ :=
  let r := Real.sqrt (1 - t ^ 2)
  selfLWC i j k l m n B V r * W t + t * selfLWD d e B V r * D t

/-- The squared norm of a mean in the two input directions. -/
noncomputable def selfLZMean (ν : Measure ℝ) (A : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∫ t, A 1 0 t ∂ν) ^ 2 / 20 + (∫ t, A 0 1 t ∂ν) ^ 2 / 280

/-- The full squared norm in the same directions. -/
noncomputable def selfLZMass (ν : Measure ℝ) (A : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∫ t, A 1 0 t ^ 2 ∂ν) / 20 + (∫ t, A 0 1 t ^ 2 ∂ν) / 280

/-- The common derivative term before multiplication by 25/9. -/
noncomputable def selfLZK (t : ℝ) : ℝ :=
  t ^ 2 * ((13 + 6 * t ^ 2) ^ 2 / 20 + 256 / 280)

/-- The integral after moving the mixed term onto the coefficients. -/
noncomputable def selfLZForm (ν : Measure ℝ) (P Z W D : ℝ → ℝ) : ℝ :=
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  ∫ t, P (r t) * W t ^ 2 + Z (r t) * selfLZK t * D t ^ 2 ∂ν

/-- The right side of one full norm comparison in (EV7). -/
noncomputable def selfLZBound (ν : Measure ℝ) (P : ℝ → ℝ) (α : ℝ) (W D : ℝ → ℝ) : ℝ :=
  let s := fun t : ℝ => 1 - t ^ 2
  let B := fun t => 6.3536 + 1.14 * s t
  let E := (∫ t, B t * D t ^ 2 ∂ν) - 50.2 * (∫ t, W t ^ 2 ∂ν) -
    13.5 * (∫ t, s t * W t ^ 2 ∂ν)
  8.30 * α * E + ∫ t, P (t ^ 2) * W t ^ 2 ∂ν

end HarmonicMap
