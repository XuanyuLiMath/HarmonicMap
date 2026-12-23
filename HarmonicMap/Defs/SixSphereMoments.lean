module

public import HarmonicMap.Defs.SixSphere

/-!
# Moments of the length of the first harmonic

`main.tex` appendix II.C. For `x_i ≥ 0`, `∑ x_i = 7`, let `φ(ξ) = (∑ x_i ξ_i²)^{1/2}` on `S⁶`. In a
singular frame `φ = |V|` for the normalized first harmonic `V = A ξ / √s`. All quantities here
depend on `x` only, by rotation invariance of the sphere measure, so they are written in the
standard coordinates of `ℝ⁷`.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- `φ(ξ) = (∑ x_i ξ_i²)^{1/2}` (`main.tex` line 3453). -/
noncomputable def firstLength (x : Fin 7 → ℝ) (ξ : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  √(∑ i, x i * ξ i ^ 2)

/-- `μ = ∫ φ`. -/
noncomputable def lengthMean (x : Fin 7 → ℝ) : ℝ :=
  ∫ ξ, firstLength x ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `Γ_i = 7 ∫ ξ_i² / φ` (`main.tex` line 3464). -/
noncomputable def lengthGamma (x : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  7 * ∫ ξ, (ξ : EuclideanSpace ℝ (Fin 7)) i ^ 2 / firstLength x ξ
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `χ_i = 7 ∫ ξ_i² / φ²` (`main.tex` line 3464). -/
noncomputable def lengthChi (x : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  7 * ∫ ξ, (ξ : EuclideanSpace ℝ (Fin 7)) i ^ 2 / firstLength x ξ ^ 2
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `ν_ij = 63 ∫ ξ_i² ξ_j² / φ²`, used for `i ≠ j` (`main.tex` line 3466). -/
noncomputable def lengthNu (x : Fin 7 → ℝ) (i j : Fin 7) : ℝ :=
  63 * ∫ ξ, (ξ : EuclideanSpace ℝ (Fin 7)) i ^ 2 * (ξ : EuclideanSpace ℝ (Fin 7)) j ^ 2
    / firstLength x ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

/-- `a_* = √s ∑ x_i / (7 Γ_i)` (`main.tex` line 3322). -/
noncomputable def lengthWeight (s : ℝ) (x : Fin 7 → ℝ) : ℝ :=
  √s * ∑ i, x i / (7 * lengthGamma x i)

/-- `Var((φ - r)²)` for the normalized measure of `S⁶`. -/
noncomputable def lengthVariance (x : Fin 7 → ℝ) (r : ℝ) : ℝ :=
  (∫ ξ, ((firstLength x ξ - r) ^ 2) ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))))
    - (∫ ξ, (firstLength x ξ - r) ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))) ^ 2

/-- The conditions on the constant `C` of (E.ID) (`main.tex` lines 3363–3372 and 3515–3516):
there are `η` with `1 + η ≥ χ_i / Γ_i²` and `c_inv` with `18 c_inv ≥ ν_ij / (Γ_i Γ_j)²` (`i ≠ j`)
such that `C ≥ c_inv`, `18 s C ≥ 1 + η` and `(C - c_inv) (18 s C - 1 - η) ≥ c_inv η`. -/
def IsInverseMomentConstant (s : ℝ) (x : Fin 7 → ℝ) (C : ℝ) : Prop :=
  ∃ η cinv : ℝ, 0 ≤ η ∧ 0 ≤ cinv ∧
    (∀ i, lengthChi x i ≤ (1 + η) * lengthGamma x i ^ 2) ∧
    (∀ i j, i ≠ j → lengthNu x i j ≤ 18 * cinv * (lengthGamma x i * lengthGamma x j) ^ 2) ∧
    cinv ≤ C ∧ 1 + η ≤ 18 * s * C ∧ cinv * η ≤ (C - cinv) * (18 * s * C - 1 - η)

end HarmonicMap
