module

public import HarmonicMap.Defs.SelfLF

/-!
# Radial coefficients for the three comparisons in (EV2)

III.6B.1 and III.6C.1 of `main.tex`. Use r as variable in the
potential so that differentiation and all three comparisons are
polynomial. The unscaled rows use the indicated multiples of
U, M, G and D. The divisors include the weight of the first column.
-/

@[expose] public section

namespace HarmonicMap

/-- Radial polynomial for an arbitrary linear combination of U, M and G. -/
noncomputable def selfLGC (i j k B V r : ℝ) : ℝ :=
  let s := r ^ 2
  let U := selfLAUB s * B + selfLAUV s * V
  let M := selfOCFiveMB r * B + selfOCFiveMV r * V
  let G := (161.5 - 188.5 * s + 54 * s ^ 2) * B + (136 - 112 * s) * V
  i * U + j * M + k * G

/-- Derivative of C with respect to the radius. -/
noncomputable def selfLGPrime (i j k B V r : ℝ) : ℝ :=
  let s := r ^ 2
  let U := ((-194.686975) - 2 * 247.43935 * s + 3 * 0.406725 * s ^ 2) * B +
    ((-100.71625) - 2 * 83.72075 * s - 3 * 0.2805 * s ^ 2) * V
  let M := (51.8925 - 3 * 4.7175 * s) * B + ((-298.03125) + 3 * 27.09375 * s) * V
  let G := ((-188.5) + 108 * s) * B - 112 * V
  i * (2 * r * U) + j * M + k * (2 * r * G)

/-- The potential in (6C.1) for a single unscaled column. -/
noncomputable def selfLGPotential (i j k d B V r : ℝ) : ℝ :=
  let s := r ^ 2
  let x := 1 - s
  let C := selfLGC i j k B V r
  let D := d * ((19 - 6 * s) * B + 16 * V)
  C * (C + (6 - 7 * s) * D - 12 * d * x * s * B) + x * r * D * selfLGPrime i j k B V r

/-- The potential after summing the two columns with the dual weights. -/
noncomputable def selfLGPrice (i j k d m r : ℝ) : ℝ :=
  (selfLGPotential i j k d 1 0 r + selfLGPotential i j k d 0 1 r / 14) / m

/-- The polynomial L₀ in (6B.1), as a function of the squared height. -/
noncomputable def selfLGL (x : ℝ) : ℝ :=
  417 - 624 * (1 - x) + 26.66 * x * (1 - x) * (9 - 24 * x)

/-- Upper bound for the trace row. -/
noncomputable def selfLGTrace (x : ℝ) : ℝ :=
  710 - 1040 * (x - 0.62) ^ 2

/-- Upper bound for the symmetric row. -/
noncomputable def selfLGSym (x : ℝ) : ℝ :=
  234 - 1310 * x + 2420 * x ^ 2 - 904 * x ^ 3

/-- Upper bound for the skew row. -/
noncomputable def selfLGSkew (x : ℝ) : ℝ :=
  239 - 735 * x + 1650 * x ^ 2 - 638 * x ^ 3

end HarmonicMap
