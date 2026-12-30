module

public import HarmonicMap.Defs.SelfRadialPair
public import HarmonicMap.Defs.SelfWJ
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The left derivative on the even quadratic

III.5G.2 of `main.tex`. The even quadratic uses its full derivative.
There is no quotient term in the undifferentiated matrix.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The left integrand of (HT2) on the even quadratic has the two arguments of (5G.1). -/
theorem self_ec_left (b v : 𝔽) {r z : ℝ} (hz : z ^ 2 = 1 - r ^ 2)
    (B D X : Fin 6 → 𝓛) :
    let mB := 51.8925 * r - 4.7175 * r ^ 3
    let mV := (-298.03125) * r + 27.09375 * r ^ 3
    let hB := (-28.5) + 167.5 * r ^ 2 - 54 * (r ^ 2) ^ 2
    let hV := (-24) + 112 * r ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := mB • b + mV • v
    let H := hB • b + hV • v
    let Dd := (13 + 6 * (1 - r ^ 2)) • b + (16 : ℝ) • v
    selfPairLeft 2 z 0 J M (selfPairDOne b v z) (selfPairD b v z) (selfPairP b v z) B D X =
      selfModeInteraction J (M - H) (M + H) B D + 2 * z * selfModeInteraction 0 (-Dd) Dd X D := by
  intro mB mV hB hV J M H Dd
  have hd : selfPairD b v z = Dd := by
    unfold selfPairD Dd
    rw [hz]
  have hh : (2 * ((2 : ℕ) : ℝ) + 8) • selfPairDOne b v z - selfPairP b v z +
      (2 * 0 : ℝ) • Dd = H := by
    unfold selfPairDOne selfPairP H hB hV
    rw [hz]
    norm_num
    module
  rw [hd, selfPairLeft, hh, zero_div, zero_smul, sub_zero]

end HarmonicMap
