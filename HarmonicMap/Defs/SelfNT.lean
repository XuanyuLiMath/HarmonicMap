module

public import HarmonicMap.Defs.SelfNP
public import HarmonicMap.Defs.SelfNI
public import HarmonicMap.Defs.SelfNS
public import HarmonicMap.Defs.SelfMR

/-!
# Testing the matrix sources on projected units

III.7B.7–8 of `main.tex`. Keep the three signed projections and
a single Frobenius bound for the remainder. The pointwise tests
on matrix units recover all entries of the projected source.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- Symmetric trace-free test matrices for individual entries. -/
noncomputable def selfNTUnitR (i j : Fin 6) : 𝕄 :=
  Real.sqrt 6 • selfAKSym (Matrix.single i j 1)

/-- Skew test matrices for individual entries. -/
noncomputable def selfNTUnitN (i j : Fin 6) : 𝕄 :=
  Real.sqrt 6 • selfAKSkew (Matrix.single i j 1)

/-- Turn a functional on the admissible matrices into its matrix of coefficients. -/
noncomputable def selfNTRead (P : 𝓟) (f : 𝕄 → ℝ) : 𝕄 :=
  Matrix.of fun i j => f (P i j)

/-- The three modes measured against the same family of test matrices. -/
def selfNTBound (ν : Measure ℝ) (P : 𝓟) (F : ℝ → 𝕄 → ℝ) (x y z : 𝕄 → ℝ)
    (s : ℝ) : Prop :=
  ∃ M : 𝕄, ‖M‖ ≤ s ∧ ∀ i j, selfNLBound ν (fun t => F t (P i j))
    (x (P i j), y (P i j), z (P i j)) (M i j)

/-- Pair the four ordered products with the corresponding angular terms. -/
noncomputable def selfNTBlock (b v : 𝔽) (f : 𝕄 → 𝔽 → 𝔽 → ℝ) (w : 𝓒) (T : 𝕄) : ℝ :=
  w.1 * f T b b + w.2.1 * f T b v + w.2.2.1 * f T v b + w.2.2.2 * f T v v

/-- The coefficients on the two lowering rows, with the test on the first input. -/
noncomputable def selfNTDirect (T : 𝕄) (x y : 𝔽) : ℝ := ⟪toEuclideanLin T x, y⟫

/-- The same products with the fixed shift on the second input. -/
noncomputable def selfNTShift (S T : 𝕄) (x y : 𝔽) : ℝ :=
  ⟪toEuclideanLin T x, toEuclideanLin S y⟫

/-- A three-term symmetric pairing in the order bb, bv, vv. -/
noncomputable def selfNTLow (b v : 𝔽) (x : 𝓡) (T : 𝕄) : ℝ :=
  x.1 * ⟪b, toEuclideanLin T b⟫ + x.2.1 * ⟪b, toEuclideanLin T v⟫ +
    x.2.2 * ⟪v, toEuclideanLin T v⟫

/-- The five signed contributions of the symmetric source before grouping. -/
noncomputable def selfNTR (S : 𝕄) (b v : 𝔽) (x : 𝓡) (R U A B : 𝓒) (T : 𝕄) : ℝ :=
  selfNTLow b v x T + selfNTBlock b v selfNTDirect R T +
    selfNTBlock b v (selfNTShift S) U T + selfNTBlock b v (selfNIRaise S) A T +
    selfNTBlock b v (selfNITangent S) B T

/-- The four signed contributions of the skew source before grouping. -/
noncomputable def selfNTN (S : 𝕄) (b v : 𝔽) (y : ℝ) (L V D : 𝓒) (N : 𝕄) : ℝ :=
  y * ⟪b, toEuclideanLin N v⟫ - selfNTBlock b v selfNTDirect L N -
    selfNTBlock b v (selfNTShift S) V N + selfNTBlock b v (selfNISkew S) D N

/-- The contracted symmetric source of III.7B.7. -/
noncomputable def selfNTSym (S : 𝕄) (b v : 𝔽) (a : 𝓡) (f : 𝓒) (w : 𝓡) (T : 𝕄) : ℝ :=
  selfNTLow b v a T + selfNTBlock b v (selfNTShift S) f T +
    (T * Sᵀ).trace * (w.1 * ‖b‖ ^ 2 + w.2.1 * ⟪b, v⟫ + w.2.2 * ‖v‖ ^ 2)

/-- The contracted skew source of III.7B.7. -/
noncomputable def selfNTSkew (S : 𝕄) (b v : 𝔽) (a : ℝ) (f : 𝓒) (N : 𝕄) : ℝ :=
  a * ⟪b, toEuclideanLin N v⟫ + selfNTBlock b v (selfNTShift S) f N

end HarmonicMap
