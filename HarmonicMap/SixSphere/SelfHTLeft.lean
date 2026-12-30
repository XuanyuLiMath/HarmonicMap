module

public import HarmonicMap.Defs.SelfRadialPair
public import HarmonicMap.Defs.SelfWJ
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The degree-three correction in the left derivative formula

III.5B.3 of `main.tex`. In (HT2) the parity correction contributes
twice the derivative coefficient on the antipodally even component.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The left derivative formula at degree three has the coefficients of (HT4). -/
theorem self_ht_left (b v : 𝔽) (odd : Bool) {r z : ℝ} (hz : z ^ 2 = 1 - r ^ 2)
    (B D X : Fin 6 → 𝓛) :
    let x := 1 - r ^ 2
    let k := 1 + 0.10 * x
    let mB := 63.75 * r * k * 0.74
    let mV := 63.75 * r * k * (-4.25)
    let hB := 14 * (8 + 1.5 * x) - (11 + 77.5 * x + 54 * x ^ 2) +
      (if odd then 0 else 2 * (13 + 6 * x))
    let hV : ℝ := 14 * 8 - (8 + 112 * x) + (if odd then 0 else 2 * 16)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := mB • b + mV • v
    let H := hB • b + hV • v
    let Dd := (13 + 6 * x) • b + (16 : ℝ) • v
    let δ : ℝ := if odd then 0 else 1
    let R := X - (δ / z) • B
    selfPairLeft 3 z δ J M (selfPairDOne b v z) (selfPairD b v z) (selfPairP b v z) B D X =
      selfModeInteraction J (M - H) (M + H) B D + 2 * z * selfModeInteraction 0 (-Dd) Dd R D := by
  intro x k mB mV hB hV J M H Dd δ R
  have hd : selfPairD b v z = Dd := by
    unfold selfPairD Dd x
    rw [hz]
  have hh : (2 * ((3 : ℕ) : ℝ) + 8) • selfPairDOne b v z - selfPairP b v z +
      (2 * δ) • Dd = H := by
    unfold selfPairDOne selfPairP H hB hV Dd δ
    rw [show z ^ 2 = x from hz]
    cases odd <;> norm_num <;> module
  rw [hd, selfPairLeft, hh]

end HarmonicMap
