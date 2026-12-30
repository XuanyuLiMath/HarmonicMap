module

public import HarmonicMap.SixSphere.SelfHTDirections
public import HarmonicMap.SixSphere.SelfHTFive
public import HarmonicMap.SixSphere.SelfHTArguments

/-!
# The matrix estimate for coupling degrees three and four

III.5B.3 of `main.tex`. The two choices of H correspond to the
two antipodal parities. Both use the same lowering projection.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The full angular operator estimate for (HT4) before Young's inequality. -/
theorem self_ht_four_matrix (b v : 𝔽) (σ : ℝ) (hσ : 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2 ≤ σ)
    (odd : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {B D : Fin 6 → 𝓛} (hb : ∀ l, B l ∈ sphericalHarmonic 5 3)
    (hD : ∀ l, D l ∈ sphericalHarmonic 5 4) :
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
    let L := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (B k))
    let K := 114.3 - 171.5 * r + 143 * r ^ 2
    let X := Real.sqrt ((∑ k, ‖B k‖ ^ 2) - 0.375 * ‖L‖ ^ 2)
    let Y := Real.sqrt (∑ k, ‖D k‖ ^ 2)
    |selfModeInteraction J (M - H) (M + H) B D| ≤
      Real.sqrt ((if odd then 60 else 76) * K) * X * Y * Real.sqrt σ := by
  intro x k mB mV h₁ h₂ J M H L K X Y
  have h₃ : M - H = (mB - h₁) • b + (mV - h₂) • v := by
    unfold M H
    rw [sub_smul, sub_smul, add_sub_add_comm]
  have h₄ : M + H = (mB + h₁) • b + (mV + h₂) • v := by
    unfold M H
    rw [add_smul mB h₁ b, add_smul mV h₂ v, add_add_add_comm]
  rw [h₃, h₄]
  refine self_ht_directions b v σ hσ (selfWJCoeffB r) mB h₁ (selfWJCoeffV r) mV h₂ _ ?_ hb hD
  intro i hi j hj
  have ht := self_ht_five hr hr' odd i j hi hj
  rw [(self_ht_arguments odd i r).1, (self_ht_arguments odd j r).2] at ht
  exact ht

end HarmonicMap
