module

public import HarmonicMap.Defs.SelfSphere
public import HarmonicMap.Defs.SelfEvenForm

/-!
# The two even forms for the moment comparison

III.3E.2, `main.tex` lines 13134–13224. Interpolate only the
fourth projection cost. The mean remains paired with the exact
quadratic until the later completion of squares.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The quadratic part at degree two, with a fractional projection cost. -/
noncomputable def selfMomentForm (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) (V : Fin 7 → 𝓛) : ℝ :=
  let m := Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
  let θ := 0.60 + 0.82 * m
  θ * selfEvenForm e x V + (1 - θ) * (∑ r, selfEvenBase e x (V r))

/-- One target block of (M.2) up to degree two, excluding angular degree one.
The signed mean pairing includes the zonal contribution. -/
noncomputable def selfMomentCost (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) (U V : Fin 7 → 𝓛) (a b : Fin 7 → ℝ) : ℝ :=
  let ℓ := x (Fin.last 6)
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  let m := Real.sqrt (spread x - (1 - ℓ) ^ 2 / 6)
  let X := Real.sqrt (∑ r, b r ^ 2)
  let Q := Real.sqrt (selfEvenAngularMass e V)
  let A := selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) (112 / 9) U
  (1.208 - 0.64 * m + 2.45 * ℓ) * X ^ 2 + (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * (∑ r, a r ^ 2) +
    (23.4 - 51.1 * m) * Q ^ 2 - 5.9 * m * X * Q - 2 * (∑ r, ⟪A r, V r⟫)

/-- Retained even tail from degree four on, in spherical energy units. -/
noncomputable def selfMomentTail (m : ℝ) (n : ℕ → ℝ) : ℝ :=
  (17.5 + 6 * m) * n 4 +
    0.757 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 6) * n (2 * i + 6))

end HarmonicMap
