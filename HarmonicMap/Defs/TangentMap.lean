module

public import HarmonicMap.Defs.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Smooth stable homogeneous maps `ℝⁿ \ {0} → Sᵏ`

The hypotheses of the SMOOTH version of `th:main` (`main.tex` lines 95–128, restricted as in
`CLAUDE.md` "Scope"): `U : ℝⁿ \ {0} → Sᵏ` smooth, homogeneous of degree zero, harmonic
(`ΔU + |∇U|² U = 0` off the origin) and stable for the second variation
`Q_U(Ψ) = ∫ (|∇Ψ|² - |∇U|² |Ψ|²)` tested on smooth `Ψ : ℝⁿ → ℝᵏ⁺¹` with compact support in
`ℝⁿ \ {0}` and `U · Ψ = 0`.

`ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with its Lebesgue measure `volume`; `Sᵏ` is
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1`. The value `U 0` is never used.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Admissible test fields for stability (`main.tex` line 122, smooth version): `Ψ` is smooth,
has compact support contained in `E \ {0}`, and is pointwise orthogonal to `U`. -/
def IsAdmissibleVariation (U Ψ : E → F) : Prop :=
  ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ (0 : E) ∉ tsupport Ψ ∧ ∀ x, ⟪U x, Ψ x⟫ = 0

/-- The second variation `Q_U(Ψ) = ∫ (|∇Ψ|² - |∇U|² |Ψ|²)` (`main.tex` lines 125–126).
For `U` smooth off `0` and `Ψ` admissible the integrand is continuous with compact support, so
the Bochner integral is a genuine integral. -/
noncomputable def secondVariation (U Ψ : E → F) : ℝ :=
  ∫ x, (gradNormSq Ψ x - gradNormSq U x * ‖Ψ x‖ ^ 2)

end General

/-- `U : ℝⁿ \ {0} → Sᵏ` is smooth and homogeneous of degree zero (`U (λ x) = U x`, `λ > 0`). -/
structure IsSmoothTangentMap (n k : ℕ)
    (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (k + 1))) : Prop where
  /-- `U` is `C^∞` on `ℝⁿ \ {0}`. -/
  contDiffOn : ContDiffOn ℝ ∞ U {0}ᶜ
  /-- `U` takes values in the unit sphere `Sᵏ ⊂ ℝᵏ⁺¹` off the origin. -/
  mapsTo_sphere : ∀ x, x ≠ 0 → U x ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  /-- Homogeneity of degree zero. -/
  homogeneous : ∀ c : ℝ, 0 < c → ∀ x, U (c • x) = U x

/-- The hypotheses of the smooth version of `th:main`: a smooth, degree-0 homogeneous map
`U : ℝⁿ \ {0} → Sᵏ` that is harmonic off the origin and stable for every admissible
test field. Nonconstancy is a separate hypothesis. -/
structure IsStableTangentMap (n k : ℕ)
    (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (k + 1))) : Prop
    extends IsSmoothTangentMap n k U where
  /-- `ΔU + |∇U|² U = 0` on `ℝⁿ \ {0}`. -/
  harmonic : IsHarmonicMapOn U {0}ᶜ
  /-- `Q_U(Ψ) ≥ 0` for every admissible `Ψ`. -/
  stable : ∀ Ψ, IsAdmissibleVariation U Ψ → 0 ≤ secondVariation U Ψ

end HarmonicMap
