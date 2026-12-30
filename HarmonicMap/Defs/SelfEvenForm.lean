module

public import HarmonicMap.Defs.SelfEven
public import HarmonicMap.Defs.SixSphere

/-!
# The quadratic form after eliminating the fourth harmonic

III.3C, `main.tex` lines 12469–12533. This is the second-degree part
of (3C.1) at the height endpoint .995, before pairing with the mean.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The three entry sums and mass contribution from a target row. -/
noncomputable def selfEvenBase (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) (φ : 𝓛) : ℝ :=
  let δ := fun i : Fin 6 => x i.castSucc - (7 - x (Fin.last 6)) / 6
  let T := selfEvenEntry e φ
  let Θ := ∑ i, x i * ∑ j, T i j ^ 2
  let Θoff := ∑ i, x i * ∑ j ∈ univ.erase i, T i j ^ 2
  9.8563 * ‖φ‖ ^ 2 + 12.293 * (Θ - Θoff) + 14.295 * Θoff -
    4 / 11 * (∑ i, selfREWeight δ i * ∑ j, T i j ^ 2)

/-- The complete degree-two form with the projected scalar and skew multipliers. -/
noncomputable def selfEvenForm (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (x : Fin 7 → ℝ) (V : Fin 7 → 𝓛) : ℝ :=
  let ℓ := x (Fin.last 6)
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
  let W := fun i => J * (1 - x i) + selfREWeight δ i
  let h := (16 : ℝ) * (2 * 2 + 7) / 9
  let F := selfREField e (Matrix.diagonal W) (selfREArray δ) h V
  (∑ r, selfEvenBase e x (V r)) -
    (∑ r, ‖(sphericalHarmonic 6 4).starProjection (F r)‖ ^ 2) / (27.636 + 20.5 * Real.sqrt v)

end HarmonicMap
