module

public import HarmonicMap.SixSphere.SelfOCLeft
public import HarmonicMap.SixSphere.SelfOCOdd
public import HarmonicMap.SixSphere.SelfOCPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The radially odd interaction from degree two to three

III.5D.2 of `main.tex`. Complete the derivative and the cubic squares at
the same latitude. At zero moments the estimate follows without division
by the size of the moments.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The payment (OC1) for the actual left-hand placement in (HT2). -/
theorem self_oc_one_pair (b v : 𝔽) {r z : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B D : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 2)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 3) (X : Fin 6 → 𝓛) :
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := (51.8925 * r - 4.7175 * r ^ 3) • b +
      ((-298.03125) * r + 27.09375 * r ^ 3) • v
    let R := X - (1 / z) • B + (3 * z) • B
    |selfPairLeft 2 z 1 J M (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) B D X| ≤
      (13.5 * g + 2.40) * (∑ l, ‖B l‖ ^ 2) + (1.44 * g / r ^ 2) * (∑ l, ‖R l‖ ^ 2) +
        (19 + 41 * σ) * (∑ l, ‖D l‖ ^ 2) := by
  intro σ g J M R
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hg : 5 / 3 * σ ≤ g := by
    unfold g σ
    linarith only [sq_nonneg ‖v‖]
  have hp := self_oc_price (sq_pos_of_pos hr) (pow_le_one₀ hr.le hr') hσ hg
    (Real.sqrt (∑ l, ‖B l‖ ^ 2)) (Real.sqrt (∑ l, ‖R l‖ ^ 2)) (Real.sqrt (∑ l, ‖D l‖ ^ 2))
  rw [Real.sq_sqrt (sum_nonneg fun l _ => sq_nonneg ‖B l‖),
    Real.sq_sqrt (sum_nonneg fun l _ => sq_nonneg ‖R l‖),
    Real.sq_sqrt (sum_nonneg fun l _ => sq_nonneg ‖D l‖)] at hp
  obtain ⟨h₁, h₂⟩ := self_oc_odd b v hr.le hr' hz hb hD R
  have he := self_oc_left b v hz B D X
  dsimp only at he
  unfold J M
  rw [he, add_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₂ h₁).trans hp)

end HarmonicMap
