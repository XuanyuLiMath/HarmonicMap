module

public import HarmonicMap.Defs.SelfSC
public import HarmonicMap.SixSphere.SelfSCCoefficients
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Collection of the low terms of the strong current

III.5C.3 of `main.tex`. Write X, Z and V for the two squared lengths
and their inner product, with Z in the middle. The constants come
from (FE2), the two completed squares and the affine test.
-/

public section

namespace HarmonicMap

/-- The low quadratic in (SC3) without the mixed norm loss. -/
theorem self_sc_balance {X Z V : ℝ} (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hz : |Z| ≤ 0.125 * X + 2 * V) :
    let M := 75 * Real.pi / 256
    let U := V - 0.4 * Z + 0.04 * X
    let H := Z - 0.2 * X
    let J := 0.74 ^ 2 * X - 2 * 0.74 * 4.25 * Z + 4.25 ^ 2 * V
    let Q := 6 / 7 * U - 1 / 7 * H + 5 / 56 * X
    let K := 5.2 * (0.2275 * X - 0.4 * Z + V) +
      (45 ^ 2 * 5 / 792) * (1 / 7 - 1.6 / 21 + 0.64 * 5 / 231) * X
    let S := (-75 * 1.69 - 2 * (8.67 + 1.02 / 7)) * (0.74 * H - 4.25 * (V - 0.2 * Z)) -
      2.04 / 14 * (0.74 * X - 4.25 * Z)
    let W := 214 * H + 15 * (V - 0.2 * Z) -
      178 * (6 / 7 * H - X / 14) - 251 * (6 / 7 * (V - 0.2 * Z) - Z / 14)
    let R := selfSCBB M * X + 2 * selfSCBV M * Z + selfSCVV M * V
    4.138 * X + 140.147 * V - 0.722 * Z - 0.065 * J ≤
      (-90.7 * U + 7.1 * H - 3.36 * X) + 0.011 * X + 0.65 * V +
      (-0.26 + 45.53 / 7 - 7.1) * Z + S - 9.14 * J - 6 * Q - K + W - R / 24 := by
  intro M U H J Q K S W R
  rw [← sub_nonneg]
  refine (self_sc_positive hx hv hz).trans_eq ?_
  unfold R W S K Q J H U M selfSCBB selfSCBV selfSCVV
  ring

end HarmonicMap
