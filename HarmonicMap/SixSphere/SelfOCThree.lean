module

public import HarmonicMap.SixSphere.SelfOCThreeMatrix
public import HarmonicMap.SixSphere.SelfOCThreePayment
public import HarmonicMap.SixSphere.SelfOCThreeMass
public import HarmonicMap.SixSphere.SelfOCThreeLeft
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The odd one-to-two interaction

III.5E.1 of `main.tex`. Use the derivative at angular degree
one. The transverse surplus on the tangential component appears
in the output weight.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The inequality (OC3) for the left placement in (HT2) at a single latitude. -/
theorem self_oc_three (b v : 𝔽) {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hz : z ^ 2 = 1 - r ^ 2)
    {P Q T : Fin 6 → 𝓛} (hp : ∀ k, P k ∈ sphericalHarmonic 5 1)
    (hq : ∀ k, Q k ∈ sphericalHarmonic 5 2) (hd : ∀ k, T k ∈ sphericalHarmonic 5 1) :
    let s := r ^ 2
    let x := 1 - s
    let WY := selfOCY r
    let WA := selfOCZ r
    let WN := WA + 6.12 + 12.67 * s
    let L₁ := 5.35 + 2.2 * x / s
    let Lh := 3.5 + 2.4 * x / s
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let L := (selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (P k))
    let A := (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (Q k))
    let Y := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (Q k))
    let X := L₁ * ((∑ k, ‖P k‖ ^ 2) - ‖L‖ ^ 2) + Lh * ‖L‖ ^ 2
    let Z := WA * ‖A‖ ^ 2 + WN * ((∑ k, ‖Q k‖ ^ 2) - ‖A‖ ^ 2 - ‖Y‖ ^ 2) + WY * ‖Y‖ ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := (51.8925 * r - 4.7175 * r ^ 3) • b +
      ((-298.03125) * r + 27.09375 * r ^ 3) • v
    let R := T - (1 / z) • P + (1.75 * z) • P
    |selfPairLeft 1 z 1 J M (selfPairDOne b v z) (selfPairD b v z) (selfPairP b v z) P Q T| ≤
      g * (X + 0.4 / s * ∑ k, ‖R k‖ ^ 2) + Z := by
  intro s x WY WA WN L₁ Lh g L A Y X Z J M R
  have hR (k : Fin 6) : R k ∈ sphericalHarmonic 5 1 :=
    Submodule.add_mem _ (Submodule.sub_mem _ (hd k) (Submodule.smul_mem _ _ (hp k)))
      (Submodule.smul_mem _ _ (hp k))
  obtain ⟨hl, hh, ha, hn, hy, hu, hv, hk, hi, hj⟩ := self_oc_three_matrix b v hr hr' hp hq hR
  obtain ⟨h₁, h₂⟩ := self_oc_three_mass hp hq
  have hX : 0 ≤ X := add_nonneg (mul_nonneg hl h₁) (mul_nonneg hh (sq_nonneg _))
  have hZ : 0 ≤ Z := add_nonneg (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hn h₂))
    (mul_nonneg hy (sq_nonneg _))
  have he := self_oc_three_left b v hz P Q T
  dsimp only at he
  unfold J M
  rw [he]
  refine self_oc_three_payment hu hv (by positivity) hX (by positivity) hZ (pow_pos hr 2)
    ?_ hi hj
  rw [hz]
  exact hk

end HarmonicMap
