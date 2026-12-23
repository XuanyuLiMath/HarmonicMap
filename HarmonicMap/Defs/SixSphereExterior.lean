module

public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.Defs.SixSphereHarmonics
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Exterior products and parity for a link `u : S⁶ → S^k`

`main.tex` II.A.2 and II.B.3–II.B.5. The exterior product `a ∧ b` of two target vectors is the skew
array `(a_α b_β - a_β b_α) / √2`, whose norm satisfies `|a ∧ b|² = |a|² |b|² - (a · b)²`. The
differential of a function `g` on the sphere in direction `a` is `conformalField g a`, and sums over
the standard basis of `ℝ⁷` are sums over an orthonormal frame of the tangent space, since the radial
derivative vanishes. The even and odd parts of `u` for the antipodal map are the paper's `p` and
`z_o`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {k : ℕ}

/-- The exterior product `a ∧ b`, normalized by `|a ∧ b|² = |a|² |b|² - (a · b)²`. -/
noncomputable def bivector (a b : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1) × Fin (k + 1)) :=
  WithLp.toLp 2 fun α => (a α.1 * b α.2 - a α.2 * b α.1) / √2

section Strain

variable (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))

/-- `|S'|² = |Fᵗ F|² - |∇u|⁴ / 6`, the squared norm of the trace-free part of `Fᵗ F`, `F = du`
(`main.tex` lines 913–917). -/
noncomputable def stressNormSq (ξ : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  (∑ i, ∑ j, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
    conformalField u (EuclideanSpace.single j 1) ξ⟫ ^ 2) - gradNormSq (homExt u) ξ ^ 2 / 6

/-- `I₂ = ∫ |∇u|⁴`. -/
noncomputable def energySq : ℝ :=
  ∫ ξ, gradNormSq (homExt u) ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `Z = ∫ |S'|²`. -/
noncomputable def stressMass : ℝ :=
  ∫ ξ, stressNormSq u ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `U = ∫ |S'|² / |∇u|²`, with quotient zero where `∇u = 0`. -/
noncomputable def stressRatio : ℝ :=
  ∫ ξ, stressNormSq u ξ / gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

end Strain

section Parity

variable (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))

/-- The even part `p = (u(ξ) + u(-ξ)) / 2`. -/
noncomputable def evenPart : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)) :=
  fun ξ => (1 / 2 : ℝ) • (u ξ + u (-ξ))

/-- The odd part `z_o = (u(ξ) - u(-ξ)) / 2`. -/
noncomputable def oddPart : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)) :=
  fun ξ => (1 / 2 : ℝ) • (u ξ - u (-ξ))

/-- `φ z_o`, `φ = |V|`. -/
noncomputable def weightedOdd : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)) :=
  fun ξ => ‖normalizedHarmonic u ξ‖ • oddPart u ξ

/-- `V · p`. -/
noncomputable def evenContraction : EuclideanSpace ℝ (Fin 7) → ℝ :=
  fun ξ => ⟪normalizedHarmonic u ξ, evenPart u ξ⟫

/-- `‖V · p‖²`. -/
noncomputable def evenContractionMass : ℝ :=
  ∫ ξ, evenContraction u ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `ℐ = d - ∫ |dφ|²` (`main.tex` line 3300). -/
noncomputable def angularDefect (x : Fin 7 → ℝ) : ℝ :=
  spread x - ∫ ξ, gradNormSq (homExt fun η => ‖normalizedHarmonic u η‖) ξ
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `ℱ = ‖Π_{≥3}(φ z_o)‖²`. The function `φ z_o` is odd, so only its first harmonic is removed. -/
noncomputable def cubicTail : ℝ :=
  (∫ ξ, ‖weightedOdd u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
    - firstHarmonicMass (weightedOdd u)

/-- `∫ φ p'`, `p' = p - ū`. -/
noncomputable def weightedEvenMean : EuclideanSpace ℝ (Fin (k + 1)) :=
  ∫ ξ, ‖normalizedHarmonic u ξ‖ • (evenPart u ξ - sphereAverage u)
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

end Parity

section Exterior

variable (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))

/-- `ℛ = ‖u ∧ du - v ∧ dv - (5/2) (u - v) ∧ dv‖²`, `v = A ξ` (`main.tex` line 3135). -/
noncomputable def currentDefect : ℝ :=
  ∫ ξ, (∑ i, ‖bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
      - bivector (firstHarmonic u ξ)
        (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
      - (5 / 2 : ℝ) • bivector (u ξ - firstHarmonic u ξ)
        (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)‖ ^ 2)
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `𝒥 = ∫ (|d(u ∧ v)|² - 6 |u ∧ v|² + |(du)ᵗ v|²)` (`main.tex` line 3136). -/
noncomputable def wedgeDefect : ℝ :=
  ∫ ξ, ((∑ i, ‖bivector (conformalField u (EuclideanSpace.single i 1) ξ) (firstHarmonic u ξ)
        + bivector (u ξ)
          (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)‖ ^ 2)
      - 6 * ‖bivector (u ξ) (firstHarmonic u ξ)‖ ^ 2
      + ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, firstHarmonic u ξ⟫ ^ 2)
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `p_A = ‖u ∧ v‖²`. -/
noncomputable def wedgeMass : ℝ :=
  ∫ ξ, ‖bivector (u ξ) (firstHarmonic u ξ)‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `‖p ∧ v‖²` for the even part `p`. -/
noncomputable def evenWedgeMass : ℝ :=
  ∫ ξ, ‖bivector (evenPart u ξ) (firstHarmonic u ξ)‖ ^ 2
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `L_A = 6 s - ∫ ⟨u ∧ du, v ∧ dv⟩` (`main.tex` line 3134). -/
noncomputable def currentLoss : ℝ :=
  6 * firstHarmonicMass u
    - ∫ ξ, (∑ i, ⟪bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ),
        bivector (firstHarmonic u ξ)
          (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)⟫)
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `U_A = ∫ |Aᵗ u|² - s` (`main.tex` line 3134). -/
noncomputable def transposeExcess : ℝ :=
  (∫ ξ, ‖(firstHarmonic u).adjoint (u ξ)‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
    - firstHarmonicMass u

/-- `U'_j = ∫ |Aᵗ u_j|² / s` (`main.tex` line 3166). -/
noncomputable def transposeMass (j : ℕ) : ℝ :=
  (∫ ξ, ‖(firstHarmonic u).adjoint (harmonicPart u j ξ)‖ ^ 2
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))) / firstHarmonicMass u

/-- `‖d_j^+‖² = ‖Π_{j+1}(V · u_j)‖²`. -/
noncomputable def raisedMass (j : ℕ) : ℝ :=
  ‖harmonicProj 6 (j + 1) fun ξ => ⟪normalizedHarmonic u ξ, harmonicPart u j ξ⟫‖ ^ 2

/-- `‖d_j^-‖² = ‖Π_{j-1}(V · u_j)‖²`, zero for `j = 0`. -/
noncomputable def loweredMass (j : ℕ) : ℝ :=
  if j = 0 then 0
  else ‖harmonicProj 6 (j - 1) fun ξ => ⟪normalizedHarmonic u ξ, harmonicPart u j ξ⟫‖ ^ 2

/-- `W_2^- = ‖Π_1(u_2 ∧ V)‖²` (`main.tex` line 3245). -/
noncomputable def loweredWedgeMass : ℝ :=
  ∑ α, ‖harmonicProj 6 1 fun ξ => bivector (harmonicPart u 2 ξ) (normalizedHarmonic u ξ) α‖ ^ 2

/-- `D'_j` of (E.PE) (`main.tex` lines 3184–3186), with `a_j = (2j+7)/(j+1)`,
`b_j = (2j+3)/(j+4)` and `ν_j = (j+1)(j+4)`. -/
noncomputable def contractionCost (j : ℕ) : ℝ :=
  5 / (((j : ℝ) + 1) * ((j : ℝ) + 4)) * transposeMass u j
    + ((j : ℝ) - 1) * ((2 * (j : ℝ) + 7) / ((j : ℝ) + 1)) / ((j : ℝ) + 4) * raisedMass u j
    + ((j : ℝ) + 6) * ((2 * (j : ℝ) + 3) / ((j : ℝ) + 4)) / ((j : ℝ) + 1) * loweredMass u j

end Exterior

end HarmonicMap
