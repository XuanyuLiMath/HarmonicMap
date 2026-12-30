module

public import HarmonicMap.Defs.QuadraticOp
public import HarmonicMap.Defs.SixSphereHarmonics

/-!
# Quadratic rotation multipliers in the matched frame

III.3A.2, `main.tex` lines 11922–11993. The two indices of the skew
array are the input and output indices in that order.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Diagonal coefficients of Ξ₀ on the unit sphere. -/
noncomputable def selfREWeight (δ : Fin 6 → ℝ) : Fin 7 → ℝ :=
  Fin.lastCases (11.5 * (1 - 1 / 7)) (fun i => -11.5 / 7 - 18 * δ i)

/-- The skew array of L, extended by zero on the last axis. -/
noncomputable def selfREArray (δ : Fin 6 → ℝ) : Fin 7 → Fin 7 → ℝ :=
  Fin.lastCases (fun _ => 0) (fun i => Fin.lastCases 0 (fun r => δ r - δ i))

/-- Component r of the skew multiplier applied to a field V. -/
noncomputable def selfRESkew (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (b : Fin 7 → Fin 7 → ℝ) (V : Fin 7 → 𝓛) (r : Fin 7) : 𝓛 :=
  ∑ i, b i r • sphereMul 6 (e r) (sphereMul 6 (e i) (V i))

/-- The scalar and skew multipliers together for a general scalar matrix D. -/
noncomputable def selfREField (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (D b : Fin 7 → Fin 7 → ℝ) (h : ℝ) (V : Fin 7 → 𝓛) (r : Fin 7) : 𝓛 :=
  (∑ p, ∑ q, D p q • sphereMul 6 (e p) (sphereMul 6 (e q) (V r))) -
    h • selfRESkew e b V r

end HarmonicMap
