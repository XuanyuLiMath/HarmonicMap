module

public import HarmonicMap.Defs.SelfLG

/-!
# Polynomial multipliers in the six rows of (6B.4)

III.6C.2–3 of `main.tex`. All polynomials take the radius
as variable. The six parameters i through n select U, νU,
M, νM, H and A. The last two select D_d and νD_d.
-/

@[expose] public section

namespace HarmonicMap

/-- Cubic multiplier ν in powers of the radius. -/
noncomputable def selfLWNu (r : ℝ) : ℝ :=
  0.45230625 * r - 0.0485775 * r ^ 3 - 0.00210375 * r ^ 5

/-- The radial derivative of ν. -/
noncomputable def selfLWNuPrime (r : ℝ) : ℝ :=
  0.45230625 - 3 * 0.0485775 * r ^ 2 - 5 * 0.00210375 * r ^ 4

/-- The two columns of H. -/
noncomputable def selfLWH (B V r : ℝ) : ℝ :=
  (-47.5 + 170.5 * r ^ 2 - 54 * r ^ 4) * B + (-40 + 112 * r ^ 2) * V

/-- The radial derivative of H. -/
noncomputable def selfLWHPrime (B V r : ℝ) : ℝ :=
  (341 * r - 216 * r ^ 3) * B + 224 * r * V

/-- Expansion of the expression for A in III.6C.3. -/
noncomputable def selfLWA (B V r : ℝ) : ℝ :=
  (107.422734375 * r - 125.817924375 * r ^ 3 + 45.767750625 * r ^ 5 -
    3.436858125 * r ^ 7 - 0.2398275 * r ^ 9) * B +
  (90.46125 * r - 77.95656 * r ^ 3 + 9.41409 * r ^ 5 + 0.57222 * r ^ 7) * V

/-- The radial derivative of A. -/
noncomputable def selfLWAPrime (B V r : ℝ) : ℝ :=
  (107.422734375 - 3 * 125.817924375 * r ^ 2 + 5 * 45.767750625 * r ^ 4 -
    7 * 3.436858125 * r ^ 6 - 9 * 0.2398275 * r ^ 8) * B +
  (90.46125 - 3 * 77.95656 * r ^ 2 + 5 * 9.41409 * r ^ 4 + 7 * 0.57222 * r ^ 6) * V

/-- The coefficient multiplying the undifferentiated input. -/
noncomputable def selfLWC (i j k l m n B V r : ℝ) : ℝ :=
  selfLGC i k 0 B V r + selfLWNu r * selfLGC j l 0 B V r +
    m * selfLWH B V r + n * selfLWA B V r

/-- The radial derivative of C. -/
noncomputable def selfLWCPrime (i j k l m n B V r : ℝ) : ℝ :=
  selfLGPrime i k 0 B V r + selfLWNuPrime r * selfLGC j l 0 B V r +
    selfLWNu r * selfLGPrime j l 0 B V r + m * selfLWHPrime B V r + n * selfLWAPrime B V r

/-- The multiplier of the weighted derivative before the factor of height. -/
noncomputable def selfLWD (d e B V r : ℝ) : ℝ :=
  (d + e * selfLWNu r) * ((19 - 6 * r ^ 2) * B + 16 * V)

/-- The radial derivative of D. -/
noncomputable def selfLWDPrime (d e B V r : ℝ) : ℝ :=
  e * selfLWNuPrime r * ((19 - 6 * r ^ 2) * B + 16 * V) -
    (d + e * selfLWNu r) * (12 * r * B)

/-- The coefficient after moving the derivative in (6A.2). -/
noncomputable def selfLWJ (i j k l m n d e B V r : ℝ) : ℝ :=
  selfLWC i j k l m n B V r + (6 - 7 * r ^ 2) * selfLWD d e B V r +
    (1 - r ^ 2) * r * selfLWDPrime d e B V r

/-- The potential for a single direction in (6C.1). -/
noncomputable def selfLWPotential (i j k l m n d e B V r : ℝ) : ℝ :=
  selfLWC i j k l m n B V r * selfLWJ i j k l m n d e B V r +
    (1 - r ^ 2) * r * selfLWD d e B V r * selfLWCPrime i j k l m n B V r

/-- Both input directions before the common weight and divisor. -/
noncomputable def selfLWPrice (i j k l m n d e r : ℝ) : ℝ :=
  selfLWPotential i j k l m n d e 1 0 r + selfLWPotential i j k l m n d e 0 1 r / 14

end HarmonicMap
