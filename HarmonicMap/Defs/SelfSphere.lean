module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.Defs.SelfEvenCore

/-!
# Moment terms in the spherical comparison

III.3C.4–5, `main.tex` lines 12599–12891. Both blocks are written
in the full target frame with the unused coordinates set to zero.
-/

open MeasureTheory Finset

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The first six target coefficients of a moment. -/
noncomputable def selfStrongMoment (a : Fin 7 → ℝ) (r : Fin 7) : ℝ :=
  if r = Fin.last 6 then 0 else a r

/-- The last target coefficient of a moment. -/
noncomputable def selfWeakMoment (a : Fin 7 → ℝ) (r : Fin 7) : ℝ :=
  if r = Fin.last 6 then a r else 0

/-- Squared mass of the angular degree-two component of the quadratic. -/
noncomputable def selfEvenAngularMass (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) : ℝ :=
  let F := selfEvenCore e V
  selfEvenDiagSq F + selfEvenOffSq F

/-- One block of (RE10) before completing the square. -/
noncomputable def selfRETenCost (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (ℓ v c : ℝ) (a b : Fin 7 → ℝ) (V : Fin 7 → 𝓛) : ℝ :=
  let m := Real.sqrt v
  let M := Real.sqrt (∑ r, a r ^ 2)
  let P := Real.sqrt (3 / 16) * Real.sqrt (∑ r, b r ^ 2)
  let Q := Real.sqrt (selfEvenAngularMass e V)
  (4.8 + 15 * ℓ) * P ^ 2 + (23.4 - 51.1 * m) * Q ^ 2 - 23 / 14 * (∑ r, a r * b r) -
    m * (12.4 * P + 2 * c * M) * Q

/-- The function P in (RE11), with the signed pairing of the two moments. -/
noncomputable def selfREPenalty (ℓ v τ c : ℝ) (a b : Fin 7 → ℝ) : ℝ :=
  let M := Real.sqrt (∑ r, a r ^ 2)
  let X := Real.sqrt (∑ r, b r ^ 2)
  (3.38 + 32.5 * v + 6.72 * ℓ) * M ^ 2 + (0.90 + 2.8125 * ℓ) * X ^ 2 -
    23 / 14 * (∑ r, a r * b r) -
    v * (2.685 * X + c * M) ^ 2 / (23.4 - 51.1 * Real.sqrt v - τ)

end HarmonicMap
