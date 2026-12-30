module

public import HarmonicMap.SixSphere.SelfPairAlgebra
public import HarmonicMap.Defs.SelfWJ
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The odd linear and quadratic coupling

III.5E.1 of `main.tex`. Moving the additional term of the shifted
derivative into the skew pairing subtracts 3.5 times the squared height
times the derivative coefficient from the argument in (HT2).
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The first derivative placement with the odd correction and the shift in (OC3). -/
theorem self_oc_three_left (b v : 𝔽) {r z : ℝ} (hz : z ^ 2 = 1 - r ^ 2)
    (B D X : Fin 6 → 𝓛) :
    let x := 1 - r ^ 2
    let hB := (-76) + 246 * r ^ 2 - 75 * (r ^ 2) ^ 2
    let hV := (-64) + 168 * r ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := (51.8925 * r - 4.7175 * r ^ 3) • b +
      ((-298.03125) * r + 27.09375 * r ^ 3) • v
    let H := hB • b + hV • v
    let Dd := (13 + 6 * x) • b + (16 : ℝ) • v
    let R := X - (1 / z) • B + (1.75 * z) • B
    selfPairLeft 1 z 1 J M (selfPairDOne b v z) (selfPairD b v z) (selfPairP b v z) B D X =
      selfModeInteraction J (M - H) (M + H) B D + 2 * z * selfModeInteraction 0 (-Dd) Dd R D := by
  intro x hB hV J M H Dd R
  have hd : selfPairD b v z = Dd := by
    unfold selfPairD Dd x
    rw [hz]
  have hh : (2 * ((1 : ℕ) : ℝ) + 8) • selfPairDOne b v z - selfPairP b v z +
      (2 * (1 : ℝ)) • Dd = H + (3.5 * z ^ 2) • Dd := by
    unfold selfPairDOne selfPairP H hB hV Dd x
    rw [hz]
    norm_num
    module
  have hr : R = X - (1 / z) • B - (-(1.75 * z)) • B := by
    rw [neg_smul, sub_neg_eq_add]
  rw [hd, selfPairLeft, hh, hr]
  simp only [self_pair_skew]
  simp only [self_pair_form, self_pair_add, self_pair_sub, self_pair_smul,
    self_pair_shift_left, self_pair_shift_right]
  ring

end HarmonicMap
