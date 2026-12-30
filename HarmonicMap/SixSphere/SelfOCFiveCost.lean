module

public import HarmonicMap.SixSphere.SelfOCFivePay
public import HarmonicMap.Defs.SelfOCFive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-direction bound in the first odd pairing

III.5E.2 of `main.tex`. The numerators include the permitted
height corrections. The trace and skew charges share a maximum in
both directions.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The full two-direction cost (5E.2) for arbitrary admissible numerator rows. -/
theorem self_oc_five_cost (b v F : 𝔽) (S N S' N' : 𝕄) (H H' : ℝ)
    (hs : Sᵀ = S ∧ S.trace = 0 ∧ Nᵀ = -N)
    (hs' : S'ᵀ = S' ∧ S'.trace = 0 ∧ N'ᵀ = -N')
    {q h n : ℝ} (hq : 0 < q) (hh : 0 < h) (hn : 0 < n) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let A := 5 / 36 * (‖S‖ ^ 2 / 20 + ‖S'‖ ^ 2 / 280)
    let B := 1 / 12 * (‖N‖ ^ 2 / 20 + ‖N'‖ ^ 2 / 280)
    let C := H ^ 2 / 720 + H' ^ 2 / 10080
    let D := g / 4 * (1 / q + max (1 / h) (1 / n))
    |selfOCFiveForm b F S N H + selfOCFiveForm v F S' N' H'| ≤
      q * A + n * B + h * C + D * ‖F‖ ^ 2 := by
  intro g A B C D
  have hb := self_oc_five_pay b F S N H hs.1 hs.2.1 hs.2.2 hq hh hn
    (show (0 : ℝ) < 20 by norm_num)
  have hv := self_oc_five_pay v F S' N' H' hs'.1 hs'.2.1 hs'.2.2 hq hh hn
    (show (0 : ℝ) < 280 by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add hb hv).trans_eq ?_)
  unfold A B C D g
  ring

end HarmonicMap
