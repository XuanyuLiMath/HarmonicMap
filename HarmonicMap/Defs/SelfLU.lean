module

public import HarmonicMap.Defs.SelfLT

/-!
# Angular costs of the six entries in (6B.4)

III.6B.3 of `main.tex`. A column contains the scalar and
the five matrix inputs, ordered hY, RY, RA, RN, NY, NN.
The same action applies before and after taking means.
-/

open MeasureTheory Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Symmetry, trace and skew conditions on a column of (6B.4). -/
def selfLUShape (X : 𝓧) : Prop :=
  let (_, S, A, T, N, R) := X
  Sᵀ = S ∧ S.trace = 0 ∧ Aᵀ = A ∧ A.trace = 0 ∧ Tᵀ = T ∧ T.trace = 0 ∧ Nᵀ = -N ∧ Rᵀ = -R

/-- Apply the six coefficients to a fixed input direction. -/
noncomputable def selfLUAct (a : 𝔽) (X : 𝓧) : 𝓢 :=
  let (h, S, A, T, N, R) := X
  (selfLSLine ((h * (Real.sqrt 5 / 6)) • a + (Real.sqrt 120)⁻¹ • toEuclideanLin S a -
    (Real.sqrt 30)⁻¹ • toEuclideanLin N a),
    selfLARaise A a, selfLATangent T a + selfLATangent R a)

/-- Weighted squared norm of the three outputs in (EV7). -/
noncomputable def selfLUCost (y z : ℝ) (f : 𝓢) : ℝ :=
  y * ‖f.1‖ ^ 2 + z * ‖f.2.1‖ ^ 2 + z * ∑ i, ‖f.2.2 i‖ ^ 2

/-- Four charges on one column, with a common upper weight on the two skew terms. -/
noncomputable def selfLUPrice (w y z n : ℝ) (X : 𝓧) : ℝ :=
  let u := w / (w - 1)
  let v := 5 * u / (5 * u - 3)
  let (h, S, A, T, N, R) := X
  w * y * (5 / 36 * h ^ 2) + u * y * (1 / 144 * ‖S‖ ^ 2) +
    z * (3 / 16 * ‖A‖ ^ 2 + 1 / 24 * ‖T‖ ^ 2) +
    v * n * (1 / 60 * ‖N‖ ^ 2 + 0.30 * ‖R‖ ^ 2)

/-- The input norm has diagonal entries 20 and 280. -/
noncomputable def selfLUPair (w y z n : ℝ) (X Y : 𝓧) : ℝ :=
  selfLUPrice w y z n X / 20 + selfLUPrice w y z n Y / 280

end HarmonicMap
