module

public import HarmonicMap.Defs.SelfRE

/-!
# Target components and last-coordinate reflection

III.3B, `main.tex` lines 12142–12161. Index i denotes round degree
2i+3 in the cost. On these odd round degrees, odd reflection parity
in the last source coordinate corresponds to even angular parity.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Keep just the last target coordinate. -/
noncomputable def selfWeakTarget (V : Fin 7 → 𝓛) (r : Fin 7) : 𝓛 :=
  if r = Fin.last 6 then V r else 0

/-- Keep the first six target coordinates. -/
noncomputable def selfStrongTarget (V : Fin 7 → 𝓛) (r : Fin 7) : 𝓛 :=
  if r = Fin.last 6 then 0 else V r

/-- Even part for reflection of the last source coordinate. -/
noncomputable def selfRadialEven (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (V : Fin 7 → 𝓛) (r : Fin 7) : 𝓛 :=
  (2 : ℝ)⁻¹ • (V r + T (V r))

/-- Odd part for reflection of the last source coordinate. -/
noncomputable def selfRadialOdd (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (V : Fin 7 → 𝓛) (r : Fin 7) : 𝓛 :=
  (2 : ℝ)⁻¹ • (V r - T (V r))

/-- Squared mass in a target frame at a single degree. -/
noncomputable def selfOddMass (V : Fin 7 → 𝓛) : ℝ := ∑ r, ‖V r‖ ^ 2

/-- The odd portion of (3A.2) including the linear contribution of P. -/
noncomputable def selfOddCost (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (δ : Fin 6 → ℝ) (P : Fin 7 → 𝓛) (V : ℕ → Fin 7 → 𝓛) : ℝ :=
  let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
  let h := fun i : ℕ => 16 * (2 * (↑(2 * i + 3) : ℝ) + 7) / 9
  let N := fun i => selfOddMass (V i)
  let M := fun i => ∑ r, ⟪Q (V i r), V i r⟫
  let C := fun i => ∑ r, ⟪selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ)
    (h i) (V i) r, V (i + 1) r⟫
  (18 * N 0 + ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * N (i + 1)) -
    2 * (∑ r, ⟪P r, V 0 r⟫) - (∑' i, M i) - 2 * (∑' i, C i)

end HarmonicMap
