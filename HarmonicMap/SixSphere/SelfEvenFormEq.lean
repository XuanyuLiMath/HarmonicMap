module

public import HarmonicMap.Defs.SelfEvenForm
public import HarmonicMap.Defs.SelfOdd

/-!
# Row expression for the full degree-two term

III.3C.2, `main.tex` lines 12469–12525. Collect the masses,
diagonal weights, and off-diagonal costs over all target rows.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Expression of (3C.1) in the normalized entry coordinates. -/
theorem self_even_form_eq (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (x : Fin 7 → ℝ) (V : Fin 7 → 𝓛) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let F := selfREField e (Matrix.diagonal W) (selfREArray δ) (h 2) V
    let P := ∑ r, ‖(sphericalHarmonic 6 4).starProjection (F r)‖ ^ 2
    let m := Real.sqrt v
    let T := fun r => selfEvenEntry e (V r)
    let Θ := ∑ r, ∑ i, x i * ∑ j, T r i j ^ 2
    let Θoff := ∑ r, ∑ i, x i * ∑ j ∈ univ.erase i, T r i j ^ 2
    let A := ∑ r, 4 / 11 * ∑ i, selfREWeight δ i * ∑ j, T r i j ^ 2
    selfEvenForm e x V =
      9.8563 * selfOddMass V + 12.293 * (Θ - Θoff) + 14.295 * Θoff -
        A - P / (27.636 + 20.5 * m) := by
  simp only [selfEvenForm, selfEvenBase, selfOddMass, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, Nat.cast_ofNat]

end HarmonicMap
